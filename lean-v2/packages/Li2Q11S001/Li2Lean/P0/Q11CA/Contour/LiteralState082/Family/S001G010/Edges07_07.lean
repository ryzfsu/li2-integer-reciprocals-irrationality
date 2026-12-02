/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082P07U : Rat := ((49979881667999660603 : Rat) / 39121162038896125625)
def q11EdgeS001G010082P07LogArgument : Rat := ((2510005352725966207667019457973190323609 : Rat) / 1530465319273567265008861088635781640625)
def q11EdgeS001G010082P07AtanArgument : Rat := ((49979881667999660603 : Rat) / 3466522923437500000)
theorem q11EdgeS001G010082P07U_exact : q11EdgeS001G010082X - pinnedEdge 7 = q11EdgeS001G010082P07U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (36 : Int) * 312969296311169005000) * (39121162038896125625 : Int) = (49979881667999660603 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 7) = N3.frac (49979881667999660603) (39121162038896125625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P07U = N3.frac (49979881667999660603) (39121162038896125625) := rfl
  have hInt9 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49979881667999660603 : Int) * 39121162038896125625 = (49979881667999660603 : Int) * 39121162038896125625 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 7) = q11EdgeS001G010082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P07LogArgument_exact : q11EdgeS001G010082P07U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P07LogArgument := by
  have hBridge1 : q11EdgeS001G010082P07U = N3.frac (49979881667999660603) (39121162038896125625) := rfl
  have hInt2 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49979881667999660603 : Int) * (49979881667999660603 : Int) * (1530465319273567265008861088635781640625 : Int) = (2497988571547248536180203051723190323609 : Int) * 39121162038896125625 * 39121162038896125625 := rfl
  have hBridge6 : (q11EdgeS001G010082P07U * q11EdgeS001G010082P07U) = N3.frac (2497988571547248536180203051723190323609) (1530465319273567265008861088635781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07U ^ 2) = (q11EdgeS001G010082P07U * q11EdgeS001G010082P07U) := pow_two q11EdgeS001G010082P07U
  have hBridge8 : (q11EdgeS001G010082P07U ^ 2) = N3.frac (2497988571547248536180203051723190323609) (1530465319273567265008861088635781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2497988571547248536180203051723190323609 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 1530465319273567265008861088635781640625) * (1530465319273567265008861088635781640625 : Int) = (2510005352725966207667019457973190323609 : Int) * 1530465319273567265008861088635781640625 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P07U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P07LogArgument = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := rfl
  have hInt23 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2510005352725966207667019457973190323609 : Int) * 1530465319273567265008861088635781640625 = (2510005352725966207667019457973190323609 : Int) * 1530465319273567265008861088635781640625 := rfl
  have hBridge26 : ((q11EdgeS001G010082P07U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P07AtanArgument_exact : q11EdgeS001G010082P07U / q11EdgeS001G010082Y = q11EdgeS001G010082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P07U = N3.frac (49979881667999660603) (39121162038896125625) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3466522923437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49979881667999660603 : Int) * 62593859262233801 * (3466522923437500000 : Int) = (49979881667999660603 : Int) * 39121162038896125625 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P07U / q11EdgeS001G010082Y) = N3.frac (49979881667999660603) (3466522923437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P07AtanArgument = N3.frac (49979881667999660603) (3466522923437500000) := rfl
  have hInt10 : (3466522923437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3466522923437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49979881667999660603 : Int) * 3466522923437500000 = (49979881667999660603 : Int) * 3466522923437500000 := rfl
  have hBridge13 : (q11EdgeS001G010082P07U / q11EdgeS001G010082Y) = q11EdgeS001G010082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P07LogK : Int := 1
def q11EdgeS001G010082P07LogDown : Rat := ((56350918989 : Rat) / 68719476736)
def q11EdgeS001G010082P07LogUp : Rat := ((901614703825 : Rat) / 1099511627776)
def q11EdgeS001G010082P07LogY : Rat := ((-12368557747 : Rat) / 125070395725)
theorem q11EdgeS001G010082P07LogK_exact : logRed q11EdgeS001G010082P07LogArgument = q11EdgeS001G010082P07LogK := by
  have hBridge1 : q11EdgeS001G010082P07LogArgument = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := rfl
  have hInt2 : (1530465319273567265008861088635781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-748876208584110044820124979158228162336 : Int) * 2510005352725966207667019457973190323609 + (1228177645323862563420206241051740533617 : Int) * 1530465319273567265008861088635781640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P07LogArgument.num = (2510005352725966207667019457973190323609 : Int) ∧ q11EdgeS001G010082P07LogArgument.den = (1530465319273567265008861088635781640625 : Nat) := N3.canonical hInt2 (-748876208584110044820124979158228162336) (1228177645323862563420206241051740533617) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2510005352725966207667019457973190323609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2510005352725966207667019457973190323609 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2510005352725966207667019457973190323609 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1530465319273567265008861088635781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1530465319273567265008861088635781640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1530465319273567265008861088635781640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2510005352725966207667019457973190323609 : Int) * 1 * (1530465319273567265008861088635781640625 : Int) = (2510005352725966207667019457973190323609 : Int) * 1530465319273567265008861088635781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P07LogArgument / pow2z (0 : Int)) = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1530465319273567265008861088635781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530465319273567265008861088635781640624 rfl
  have hInt41 : (4 : Int) * 1530465319273567265008861088635781640625 < (2510005352725966207667019457973190323609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408154781083629562965614019376444408326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2510005352725966207667019457973190323609 : Int) - (Nat.log2 1530465319273567265008861088635781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G010082P07LogDown_exact : rdn (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK) = q11EdgeS001G010082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogArgument = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := rfl
  have hInt10 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3060930638547134530017722177271563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2510005352725966207667019457973190323609 : Int) * 1 * (3060930638547134530017722177271563281250 : Int) = (2510005352725966207667019457973190323609 : Int) * 1530465319273567265008861088635781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK) = N3.frac (2510005352725966207667019457973190323609) (3060930638547134530017722177271563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3060930638547134530017722177271563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901614703824 : Int) * 3060930638547134530017722177271563281250 ≤ (2510005352725966207667019457973190323609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2718246908522197294550762237491430463584 rfl
  have hInt18 : (2510005352725966207667019457973190323609 : Int) * 1099511627776 < ((901614703824 : Int)+1) * 3060930638547134530017722177271563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342683730024937235466959939780132817665 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK)) = N3.frac (901614703824) 1099511627776 := root129_rdn_cert (901614703824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P07LogDown = N3.frac (56350918989) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901614703824 : Int) * 68719476736 = (56350918989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK)) = q11EdgeS001G010082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P07LogUp_exact : rup (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK) = q11EdgeS001G010082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogArgument = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := rfl
  have hInt10 : (1530465319273567265008861088635781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3060930638547134530017722177271563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2510005352725966207667019457973190323609 : Int) * 1 * (3060930638547134530017722177271563281250 : Int) = (2510005352725966207667019457973190323609 : Int) * 1530465319273567265008861088635781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK) = N3.frac (2510005352725966207667019457973190323609) (3060930638547134530017722177271563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3060930638547134530017722177271563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901614703825 : Int)-1) * 3060930638547134530017722177271563281250 < (2510005352725966207667019457973190323609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2718246908522197294550762237491430463583 rfl
  have hInt18 : (2510005352725966207667019457973190323609 : Int) * 1099511627776 ≤ (901614703825 : Int) * 3060930638547134530017722177271563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342683730024937235466959939780132817666 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK)) = N3.frac (901614703825) 1099511627776 := root129_rup_cert (901614703825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P07LogUp = N3.frac (901614703825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901614703825 : Int) * 1099511627776 = (901614703825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P07LogArgument / pow2z q11EdgeS001G010082P07LogK)) = q11EdgeS001G010082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P07LogY_exact : logCoordinate q11EdgeS001G010082P07LogDown = q11EdgeS001G010082P07LogY := by
  have hBridge1 : q11EdgeS001G010082P07LogDown = N3.frac (56350918989) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56350918989 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12368557747 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P07LogDown - (1 : Rat)) = N3.frac (-12368557747) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56350918989 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125070395725 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P07LogDown + (1 : Rat)) = N3.frac (125070395725) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12368557747 : Int) * 68719476736 * (125070395725 : Int) = (-12368557747 : Int) * 68719476736 * (125070395725 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P07LogDown - (1 : Rat)) / (q11EdgeS001G010082P07LogDown + (1 : Rat))) = N3.frac (-12368557747) (125070395725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P07LogDown = ((q11EdgeS001G010082P07LogDown - (1 : Rat)) / (q11EdgeS001G010082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P07LogDown = N3.frac (-12368557747) (125070395725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt23 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12368557747 : Int) * 125070395725 = (-12368557747 : Int) * 125070395725 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P07LogDown = q11EdgeS001G010082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P07LogH0 : Rat := ((93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316 : Rat) / 92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875)
def q11EdgeS001G010082P07LogH1 : Rat := ((1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049 : Rat) / 5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875)
def q11EdgeS001G010082P07LogH2 : Rat := ((76320055022173404806132905414253477884300007636270954193335260667936 : Rat) / 378932921658482929723581202670862630085926653021165382642475341796875)
def q11EdgeS001G010082P07LogH3 : Rat := ((24410151881733536292576600178302750196554379103 : Rat) / 169570902057191589650694817189533692239114453125)
def q11EdgeS001G010082P07LogH4 : Rat := ((173445473741556944475956 : Rat) / 1548617784794001729286875)
def q11EdgeS001G010082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P07LogP1 : Rat := ((152981220740873716009 : Rat) / 15642603886808098275625)
def q11EdgeS001G010082P07LogP2 : Rat := ((23403253899367930430874565032984382888081 : Rat) / 244691056359583823449776070980568098469140625)
def q11EdgeS001G010082P07LogP3 : Rat := ((3580258350833918909317154580361122634914428244376242024988729 : Rat) / 3827605269277605350743244471422854849352794474961266491338134765625)
def q11EdgeS001G010082P07LogP4 : Rat := ((547712293078280240782987200978205187941243768111149543138658634037530690571862561 : Rat) / 59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625)
def q11EdgeS001G010082P07LogP5 : Rat := ((83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049 : Rat) / 936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625)
def q11EdgeS001G010082P07LogP6 : Rat := ((12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441 : Rat) / 14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625)
theorem q11EdgeS001G010082P07LogH6_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 6 0 = q11EdgeS001G010082P07LogH6 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P07LogH5_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 5 1 = q11EdgeS001G010082P07LogH5 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152981220740873716009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15642603886808098275625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH6)) = q11EdgeS001G010082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 5 0 q11EdgeS001G010082P07LogH6 q11EdgeS001G010082P07LogH5 q11EdgeS001G010082P07LogH6_exact hBridge32
theorem q11EdgeS001G010082P07LogH4_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 4 2 = q11EdgeS001G010082P07LogH4 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH4 = N3.frac (173445473741556944475956) (1548617784794001729286875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172068642754889081031875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152981220740873716009 : Int) * (1 : Int) * (172068642754889081031875 : Int) = (152981220740873716009 : Int) * 15642603886808098275625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH5) = N3.frac (152981220740873716009) (172068642754889081031875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172068642754889081031875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1548617784794001729286875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172068642754889081031875 + (152981220740873716009 : Int) * 9) * (1548617784794001729286875 : Int) = (173445473741556944475956 : Int) * 9 * 172068642754889081031875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH5)) = N3.frac (173445473741556944475956) (1548617784794001729286875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1548617784794001729286875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1548617784794001729286875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173445473741556944475956 : Int) * 1548617784794001729286875 = (173445473741556944475956 : Int) * 1548617784794001729286875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH5)) = q11EdgeS001G010082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 4 1 q11EdgeS001G010082P07LogH5 q11EdgeS001G010082P07LogH4 q11EdgeS001G010082P07LogH5_exact hBridge32
theorem q11EdgeS001G010082P07LogH3_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 3 3 = q11EdgeS001G010082P07LogH3 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH3 = N3.frac (24410151881733536292576600178302750196554379103) (169570902057191589650694817189533692239114453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P07LogH4 = N3.frac (173445473741556944475956) (1548617784794001729286875) := rfl
  have hInt19 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1548617784794001729286875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24224414579598798521527831027076241748444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152981220740873716009 : Int) * (173445473741556944475956 : Int) * (24224414579598798521527831027076241748444921875 : Int) = (26533900304962538721252735889501206872779604 : Int) * 15642603886808098275625 * 1548617784794001729286875 := rfl
  have hBridge23 : ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH4) = N3.frac (26533900304962538721252735889501206872779604) (24224414579598798521527831027076241748444921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24224414579598798521527831027076241748444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169570902057191589650694817189533692239114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24224414579598798521527831027076241748444921875 + (26533900304962538721252735889501206872779604 : Int) * 7) * (169570902057191589650694817189533692239114453125 : Int) = (24410151881733536292576600178302750196554379103 : Int) * 7 * 24224414579598798521527831027076241748444921875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH4)) = N3.frac (24410151881733536292576600178302750196554379103) (169570902057191589650694817189533692239114453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169570902057191589650694817189533692239114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169570902057191589650694817189533692239114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24410151881733536292576600178302750196554379103 : Int) * 169570902057191589650694817189533692239114453125 = (24410151881733536292576600178302750196554379103 : Int) * 169570902057191589650694817189533692239114453125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH4)) = q11EdgeS001G010082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 3 2 q11EdgeS001G010082P07LogH4 q11EdgeS001G010082P07LogH3 q11EdgeS001G010082P07LogH4_exact hBridge32
theorem q11EdgeS001G010082P07LogH2_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 2 4 = q11EdgeS001G010082P07LogH2 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH2 = N3.frac (76320055022173404806132905414253477884300007636270954193335260667936) (378932921658482929723581202670862630085926653021165382642475341796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P07LogH3 = N3.frac (24410151881733536292576600178302750196554379103) (169570902057191589650694817189533692239114453125) := rfl
  have hInt19 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169570902057191589650694817189533692239114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (378932921658482929723581202670862630085926653021165382642475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152981220740873716009 : Int) * (24410151881733536292576600178302750196554379103 : Int) * (378932921658482929723581202670862630085926653021165382642475341796875 : Int) = (533470690476818861416664880080951867114677032037877664840192308561 : Int) * 15642603886808098275625 * 169570902057191589650694817189533692239114453125 := rfl
  have hBridge23 : ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH3) = N3.frac (533470690476818861416664880080951867114677032037877664840192308561) (378932921658482929723581202670862630085926653021165382642475341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378932921658482929723581202670862630085926653021165382642475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378932921658482929723581202670862630085926653021165382642475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 378932921658482929723581202670862630085926653021165382642475341796875 + (533470690476818861416664880080951867114677032037877664840192308561 : Int) * 5) * (378932921658482929723581202670862630085926653021165382642475341796875 : Int) = (76320055022173404806132905414253477884300007636270954193335260667936 : Int) * 5 * 378932921658482929723581202670862630085926653021165382642475341796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH3)) = N3.frac (76320055022173404806132905414253477884300007636270954193335260667936) (378932921658482929723581202670862630085926653021165382642475341796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378932921658482929723581202670862630085926653021165382642475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378932921658482929723581202670862630085926653021165382642475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76320055022173404806132905414253477884300007636270954193335260667936 : Int) * 378932921658482929723581202670862630085926653021165382642475341796875 = (76320055022173404806132905414253477884300007636270954193335260667936 : Int) * 378932921658482929723581202670862630085926653021165382642475341796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH3)) = q11EdgeS001G010082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 2 3 q11EdgeS001G010082P07LogH3 q11EdgeS001G010082P07LogH2 q11EdgeS001G010082P07LogH3_exact hBridge32
theorem q11EdgeS001G010082P07LogH1_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 1 5 = q11EdgeS001G010082P07LogH1 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH1 = N3.frac (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049) (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P07LogH2 = N3.frac (76320055022173404806132905414253477884300007636270954193335260667936) (378932921658482929723581202670862630085926653021165382642475341796875) := rfl
  have hInt19 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378932921658482929723581202670862630085926653021165382642475341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152981220740873716009 : Int) * (76320055022173404806132905414253477884300007636270954193335260667936 : Int) * (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) = (11675535184302737289085028662708608303372923688999492840331682330807379754542403716187424 : Int) * 15642603886808098275625 * 378932921658482929723581202670862630085926653021165382642475341796875 := rfl
  have hBridge23 : ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH2) = N3.frac (11675535184302737289085028662708608303372923688999492840331682330807379754542403716187424) (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 + (11675535184302737289085028662708608303372923688999492840331682330807379754542403716187424 : Int) * 3) * (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) = (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049 : Int) * 3 * 5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH2)) = N3.frac (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049) (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049 : Int) * 5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 = (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049 : Int) * 5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH2)) = q11EdgeS001G010082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 1 4 q11EdgeS001G010082P07LogH2 q11EdgeS001G010082P07LogH1 q11EdgeS001G010082P07LogH2_exact hBridge32
theorem q11EdgeS001G010082P07LogH0_exact : hsum (q11EdgeS001G010082P07LogY ^ 2) 0 6 = q11EdgeS001G010082P07LogH0 := by
  have hBridge1 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt2 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge6 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge8 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P07LogH0 = N3.frac (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316) (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P07LogH1 = N3.frac (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049) (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875) := rfl
  have hInt19 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (152981220740873716009 : Int) * (1987508066242480631265258194462346403014134427776847769059829406528241622169171462554078049 : Int) * (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) = (304051410206107989432257697143546942707870487435780551122744990882223636476410390951803392614356978279646786441 : Int) * 15642603886808098275625 * 5927497593174533681928519497398913384132284512263544828658493172592302727243887176513671875 := rfl
  have hBridge23 : ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH1) = N3.frac (304051410206107989432257697143546942707870487435780551122744990882223636476410390951803392614356978279646786441) (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 + (304051410206107989432257697143546942707870487435780551122744990882223636476410390951803392614356978279646786441 : Int) * 1) * (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) = (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316 : Int) * 1 * 92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH1)) = N3.frac (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316) (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316 : Int) * 92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 = (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316 : Int) * 92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P07LogY ^ 2) * q11EdgeS001G010082P07LogH1)) = q11EdgeS001G010082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 0 5 q11EdgeS001G010082P07LogH1 q11EdgeS001G010082P07LogH0 q11EdgeS001G010082P07LogH1_exact hBridge32
theorem q11EdgeS001G010082P07LogP0_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P07LogP0 := by
  have hBridge1 : q11EdgeS001G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P07LogP1_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P07LogP1 := by
  have hBridge1 : q11EdgeS001G010082P07LogP1 = N3.frac (152981220740873716009) (15642603886808098275625) := rfl
  have hBridge2 : q11EdgeS001G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt4 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge8 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge10 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (152981220740873716009 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 1 * 15642603886808098275625 := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogP0 * (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152981220740873716009 : Int) * 15642603886808098275625 = (152981220740873716009 : Int) * 15642603886808098275625 := rfl
  have hBridge19 : (q11EdgeS001G010082P07LogP0 * (q11EdgeS001G010082P07LogY ^ 2)) = q11EdgeS001G010082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 0 q11EdgeS001G010082P07LogP0 q11EdgeS001G010082P07LogP1 q11EdgeS001G010082P07LogP0_exact hBridge19
theorem q11EdgeS001G010082P07LogP2_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P07LogP2 := by
  have hBridge1 : q11EdgeS001G010082P07LogP2 = N3.frac (23403253899367930430874565032984382888081) (244691056359583823449776070980568098469140625) := rfl
  have hBridge2 : q11EdgeS001G010082P07LogP1 = N3.frac (152981220740873716009) (15642603886808098275625) := rfl
  have hBridge3 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt4 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge8 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge10 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge9.trans hBridge8
  have hInt11 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244691056359583823449776070980568098469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152981220740873716009 : Int) * (152981220740873716009 : Int) * (244691056359583823449776070980568098469140625 : Int) = (23403253899367930430874565032984382888081 : Int) * 15642603886808098275625 * 15642603886808098275625 := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogP1 * (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (23403253899367930430874565032984382888081) (244691056359583823449776070980568098469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244691056359583823449776070980568098469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244691056359583823449776070980568098469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23403253899367930430874565032984382888081 : Int) * 244691056359583823449776070980568098469140625 = (23403253899367930430874565032984382888081 : Int) * 244691056359583823449776070980568098469140625 := rfl
  have hBridge19 : (q11EdgeS001G010082P07LogP1 * (q11EdgeS001G010082P07LogY ^ 2)) = q11EdgeS001G010082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 1 q11EdgeS001G010082P07LogP1 q11EdgeS001G010082P07LogP2 q11EdgeS001G010082P07LogP1_exact hBridge19
theorem q11EdgeS001G010082P07LogP3_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P07LogP3 := by
  have hBridge1 : q11EdgeS001G010082P07LogP3 = N3.frac (3580258350833918909317154580361122634914428244376242024988729) (3827605269277605350743244471422854849352794474961266491338134765625) := rfl
  have hBridge2 : q11EdgeS001G010082P07LogP2 = N3.frac (23403253899367930430874565032984382888081) (244691056359583823449776070980568098469140625) := rfl
  have hBridge3 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt4 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge8 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge10 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge9.trans hBridge8
  have hInt11 : (244691056359583823449776070980568098469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3827605269277605350743244471422854849352794474961266491338134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23403253899367930430874565032984382888081 : Int) * (152981220740873716009 : Int) * (3827605269277605350743244471422854849352794474961266491338134765625 : Int) = (3580258350833918909317154580361122634914428244376242024988729 : Int) * 244691056359583823449776070980568098469140625 * 15642603886808098275625 := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogP2 * (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (3580258350833918909317154580361122634914428244376242024988729) (3827605269277605350743244471422854849352794474961266491338134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3827605269277605350743244471422854849352794474961266491338134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3827605269277605350743244471422854849352794474961266491338134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3580258350833918909317154580361122634914428244376242024988729 : Int) * 3827605269277605350743244471422854849352794474961266491338134765625 = (3580258350833918909317154580361122634914428244376242024988729 : Int) * 3827605269277605350743244471422854849352794474961266491338134765625 := rfl
  have hBridge19 : (q11EdgeS001G010082P07LogP2 * (q11EdgeS001G010082P07LogY ^ 2)) = q11EdgeS001G010082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 2 q11EdgeS001G010082P07LogP2 q11EdgeS001G010082P07LogP3 q11EdgeS001G010082P07LogP2_exact hBridge19
theorem q11EdgeS001G010082P07LogP4_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P07LogP4 := by
  have hBridge1 : q11EdgeS001G010082P07LogP4 = N3.frac (547712293078280240782987200978205187941243768111149543138658634037530690571862561) (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625) := rfl
  have hBridge2 : q11EdgeS001G010082P07LogP3 = N3.frac (3580258350833918909317154580361122634914428244376242024988729) (3827605269277605350743244471422854849352794474961266491338134765625) := rfl
  have hBridge3 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt4 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge8 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge10 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge9.trans hBridge8
  have hInt11 : (3827605269277605350743244471422854849352794474961266491338134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3580258350833918909317154580361122634914428244376242024988729 : Int) * (152981220740873716009 : Int) * (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 : Int) = (547712293078280240782987200978205187941243768111149543138658634037530690571862561 : Int) * 3827605269277605350743244471422854849352794474961266491338134765625 * 15642603886808098275625 := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogP3 * (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (547712293078280240782987200978205187941243768111149543138658634037530690571862561) (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (547712293078280240782987200978205187941243768111149543138658634037530690571862561 : Int) * 59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 = (547712293078280240782987200978205187941243768111149543138658634037530690571862561 : Int) * 59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 := rfl
  have hBridge19 : (q11EdgeS001G010082P07LogP3 * (q11EdgeS001G010082P07LogY ^ 2)) = q11EdgeS001G010082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 3 q11EdgeS001G010082P07LogP3 q11EdgeS001G010082P07LogP4 q11EdgeS001G010082P07LogP3_exact hBridge19
theorem q11EdgeS001G010082P07LogP5_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P07LogP5 := by
  have hBridge1 : q11EdgeS001G010082P07LogP5 = N3.frac (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049) (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625) := rfl
  have hBridge2 : q11EdgeS001G010082P07LogP4 = N3.frac (547712293078280240782987200978205187941243768111149543138658634037530690571862561) (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625) := rfl
  have hBridge3 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt4 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge8 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge10 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge9.trans hBridge8
  have hInt11 : (59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (547712293078280240782987200978205187941243768111149543138658634037530690571862561 : Int) * (152981220740873716009 : Int) * (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 : Int) = (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049 : Int) * 59873713062369027090187065630292054385174591032965099279378718915073764921655426025390625 * 15642603886808098275625 := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogP4 * (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049) (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049 : Int) * 936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 = (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049 : Int) * 936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 := rfl
  have hBridge19 : (q11EdgeS001G010082P07LogP4 * (q11EdgeS001G010082P07LogY ^ 2)) = q11EdgeS001G010082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 4 q11EdgeS001G010082P07LogP4 q11EdgeS001G010082P07LogP5 q11EdgeS001G010082P07LogP4_exact hBridge19
theorem q11EdgeS001G010082P07LogP6_exact : (q11EdgeS001G010082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P07LogP6 := by
  have hBridge1 : q11EdgeS001G010082P07LogP6 = N3.frac (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441) (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625) := rfl
  have hBridge2 : q11EdgeS001G010082P07LogP5 = N3.frac (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049) (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625) := rfl
  have hBridge3 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hInt4 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge8 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge10 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge9.trans hBridge8
  have hInt11 : (936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83789695209898508613591108766002022397789357372352259545615483968435642174243406148464176824493439049 : Int) * (152981220740873716009 : Int) * (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 : Int) = (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441 : Int) * 936580776667046547807965914164332608334973111394518922668289032425107452016730332950627288284511661529541015625 * 15642603886808098275625 := rfl
  have hBridge15 : (q11EdgeS001G010082P07LogP5 * (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441) (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441 : Int) * 14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 = (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441 : Int) * 14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 := rfl
  have hBridge19 : (q11EdgeS001G010082P07LogP5 * (q11EdgeS001G010082P07LogY ^ 2)) = q11EdgeS001G010082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07LogY ^ 2) 5 q11EdgeS001G010082P07LogP5 q11EdgeS001G010082P07LogP6 q11EdgeS001G010082P07LogP5_exact hBridge19
def q11EdgeS001G010082P07LogPositive : QI := ⟨((271971384399 : Rat) / 549755813888), ((543942768801 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P07LogPositive_exact : logPos q11EdgeS001G010082P07LogArgument q11EdgeS001G010082P07LogK = q11EdgeS001G010082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P07LogArgument q11EdgeS001G010082P07LogK q11EdgeS001G010082P07LogDown q11EdgeS001G010082P07LogUp q11EdgeS001G010082P07LogY q11EdgeS001G010082P07LogH0 q11EdgeS001G010082P07LogP6 q11EdgeS001G010082P07LogPositive
    q11EdgeS001G010082P07LogDown_exact q11EdgeS001G010082P07LogUp_exact q11EdgeS001G010082P07LogY_exact q11EdgeS001G010082P07LogH0_exact q11EdgeS001G010082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07LogDown = N3.frac (56350918989) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G010082P07LogUp = N3.frac (901614703825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P07LogY = N3.frac (-12368557747) (125070395725) := rfl
  have hBridge7 : q11EdgeS001G010082P07LogH0 = N3.frac (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316) (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875) := rfl
  have hBridge8 : q11EdgeS001G010082P07LogP6 = N3.frac (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441) (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56350918989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56350918988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125070395725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125070395724 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12368557747 : Int) * 1 < (0 : Int) * 125070395725 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12368557746 rfl
  have hBridge16 : q11EdgeS001G010082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082P07LogY) = N3.frac (12368557747) (125070395725) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12368557747) (125070395725))
  have hInt18 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12368557747 : Int) * (93025548300243716222420883199412475167870208515493153895283359200967861386132713353063904932781011469704207333316 : Int) * (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) = (-1150591866097902098270893389990675315586006193024808218136970219205314771845473930113168907542420093668105829410979822999052 : Int) * 125070395725 * 92721496890037608232988625502268928225162338028057373344160614210085637749656302962112101540166654491424560546875 := rfl
  have hBridge22 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0) = N3.frac (-1150591866097902098270893389990675315586006193024808218136970219205314771845473930113168907542420093668105829410979822999052) (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1150591866097902098270893389990675315586006193024808218136970219205314771845473930113168907542420093668105829410979822999052 : Int) * (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) = (-2301183732195804196541786779981350631172012386049616436273940438410629543690947860226337815084840187336211658821959645998104 : Int) * 1 * 11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) = N3.frac (-2301183732195804196541786779981350631172012386049616436273940438410629543690947860226337815084840187336211658821959645998104) (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1832351599115715333503899668850669439719726840772010826629674839937637355529572669470542922960574864687885191389263429650222642719745635986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12368557747 : Int) * (12818249858716012777306691716474023342431553970097892518331620795289511482043089129741503478184825219891371377272577035441 : Int) * (1832351599115715333503899668850669439719726840772010826629674839937637355529572669470542922960574864687885191389263429650222642719745635986328125 : Int) = (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * 125070395725 * 14650562097401689767491935940707758080612140325679862852530163288068842923856293487157613476564978420179098632889237463474273681640625 := rfl
  have hBridge32 : ((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) = N3.frac (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427) (1832351599115715333503899668850669439719726840772010826629674839937637355529572669470542922960574864687885191389263429650222642719745635986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125070395725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12368557747 : Int) * (-12368557747 : Int) * (15642603886808098275625 : Int) = (152981220740873716009 : Int) * 125070395725 * 125070395725 := rfl
  have hBridge37 : (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) = N3.frac (152981220740873716009) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082P07LogY ^ 2) = (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogY) := pow_two q11EdgeS001G010082P07LogY
  have hBridge39 : (q11EdgeS001G010082P07LogY ^ 2) = N3.frac (152981220740873716009) (15642603886808098275625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15642603886808098275625 - (152981220740873716009 : Int) * 1) * (15642603886808098275625 : Int) = (15489622666067224559616 : Int) * 1 * 15642603886808098275625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2)) = N3.frac (15489622666067224559616) (15642603886808098275625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1832351599115715333503899668850669439719726840772010826629674839937637355529572669470542922960574864687885191389263429650222642719745635986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15642603886808098275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1814431604050468363658549948286579793452874882296589471844174548457980858444710531742196314788322535121255732911416987484160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15489622666067224559616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * 15642603886808098275625 * (1814431604050468363658549948286579793452874882296589471844174548457980858444710531742196314788322535121255732911416987484160000000000000000000000 : Int) = (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * 1832351599115715333503899668850669439719726840772010826629674839937637355529572669470542922960574864687885191389263429650222642719745635986328125 * (15489622666067224559616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))) = N3.frac (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427) (1814431604050468363658549948286579793452874882296589471844174548457980858444710531742196314788322535121255732911416987484160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1814431604050468363658549948286579793452874882296589471844174548457980858444710531742196314788322535121255732911416987484160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * (907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 : Int) = (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * 1 * 1814431604050468363658549948286579793452874882296589471844174548457980858444710531742196314788322535121255732911416987484160000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2)))) = N3.frac (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427) (907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G010082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G010082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G010082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901614703825 : Int) * 68719476736 - (56350918989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G010082P07LogUp - q11EdgeS001G010082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901614703824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56350918989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (901614703824 : Int) = (1 : Int) * 1099511627776 * (56350918989 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082P07LogUp - q11EdgeS001G010082P07LogDown) / q11EdgeS001G010082P07LogDown) = N3.frac (1) (901614703824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2301183732195804196541786779981350631172012386049616436273940438410629543690947860226337815084840187336211658821959645998104 : Int) * 907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 - (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * 11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375) * (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 : Int) = (-132016547026061815785316149085204045327818977079369217301426398592499926603549760761952373604097031707862212254432680678789293003249024803129743 : Int) * 11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 * 907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) = N3.frac (-132016547026061815785316149085204045327818977079369217301426398592499926603549760761952373604097031707862212254432680678789293003249024803129743) (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-132016547026061815785316149085204045327818977079369217301426398592499926603549760761952373604097031707862212254432680678789293003249024803129743 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000) * (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 : Int) = (329128441551633287176243074150862471028345374550423176726058020932079099542186808337420838580513253452124167920424650062260781455177903978526321 : Int) * 665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogK : Rat) * L2.lo)) = N3.frac (329128441551633287176243074150862471028345374550423176726058020932079099542186808337420838580513253452124167920424650062260781455177903978526321) (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2301183732195804196541786779981350631172012386049616436273940438410629543690947860226337815084840187336211658821959645998104 : Int) * 907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 + (158543263593003595309707667624735508936290630674102894855983907902644388349069501443475760952530365471328399946818792422358074111427 : Int) * 11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375) * (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) = (-1980248205387439284980696157181247111229540474993939865646565715200667253079388234885606075029699008876977515776120985383009381615443494416494751 : Int) * 11596714308251360471832405390992601738492675519535351837158234637214468999488512294211850221440025459691818406581878662109375 * 907215802025234181829274974143289896726437441148294735922087274228990429222355265871098157394161267560627866455708493742080000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) = N3.frac (-1980248205387439284980696157181247111229540474993939865646565715200667253079388234885606075029699008876977515776120985383009381615443494416494751) (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901614703824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1980248205387439284980696157181247111229540474993939865646565715200667253079388234885606075029699008876977515776120985383009381615443494416494751 : Int) * 901614703824 + (1 : Int) * 9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000) * (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) = (-1980248205376370949715141744698129931152356626672877913270578127365901000780736997354315185911624825144369678581724601761889381615443494416494751 : Int) * 9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 * 901614703824 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogUp - q11EdgeS001G010082P07LogDown) / q11EdgeS001G010082P07LogDown)) = N3.frac (-1980248205376370949715141744698129931152356626672877913270578127365901000780736997354315185911624825144369678581724601761889381615443494416494751) (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1980248205376370949715141744698129931152356626672877913270578127365901000780736997354315185911624825144369678581724601761889381615443494416494751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000) * (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Int) = (4936926623289055594718225977665145390190230672489584186005678977355415633500454499152801891578975360180008103772471133297028641791973230739509089 : Int) * 9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogUp - q11EdgeS001G010082P07LogDown) / q11EdgeS001G010082P07LogDown)) + ((q11EdgeS001G010082P07LogK : Rat) * L2.hi)) = N3.frac (4936926623289055594718225977665145390190230672489584186005678977355415633500454499152801891578975360180008103772471133297028641791973230739509089) (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543942768798 : Int) * 665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 ≤ (329128441551633287176243074150862471028345374550423176726058020932079099542186808337420838580513253452124167920424650062260781455177903978526321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484719800293481745707690608036567464381940104377491762671677322554546918808633409471279091724733080151126886633960623067235187097301752370692096 rfl
  have hInt115 : (329128441551633287176243074150862471028345374550423176726058020932079099542186808337420838580513253452124167920424650062260781455177903978526321 : Int) * 1099511627776 < ((543942768798 : Int)+1) * 665291588151838400008134981038412590932720790175416139676197334434592981429727194972138648755718262877793768734186228744192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180571787858356654300444373001845126550780685797924377004520011880046062621093785500859557030985182726666882100225605676956812902698247629307903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogK : Rat) * L2.lo))) = N3.frac (543942768798) 1099511627776 := root129_rdn_cert (543942768798 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543942768801 : Int)-1) * 9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 < (4936926623289055594718225977665145390190230672489584186005678977355415633500454499152801891578975360180008103772471133297028641791973230739509089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316856255593131105068369796874372121850460145317348759174754580131067272281988836110063992615623541838934940198284658642908501415278681536856063 rfl
  have hInt119 : (4936926623289055594718225977665145390190230672489584186005678977355415633500454499152801891578975360180008103772471133297028641791973230739509089 : Int) * 1099511627776 ≤ (543942768801 : Int) * 9979373822277576000122024715576188863990811852631242095142960016518894721445907924582079731335773943166906531012793431162880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6662517566684444895053654918701816742140351707313893335968205436387827449163919088472015738720150401327971590814508772519971498584721318463143936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogUp - q11EdgeS001G010082P07LogDown) / q11EdgeS001G010082P07LogDown)) + ((q11EdgeS001G010082P07LogK : Rat) * L2.hi))) = N3.frac (543942768801) 1099511627776 := root129_rup_cert (543942768801 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082P07LogPositive.lo = N3.frac (271971384399) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G010082P07LogPositive.hi = N3.frac (543942768801) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543942768798 : Int) * 549755813888 = (271971384399 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogK : Rat) * L2.lo))) = q11EdgeS001G010082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543942768801 : Int) * 1099511627776 = (543942768801 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082P07LogY * q11EdgeS001G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P07LogY) * q11EdgeS001G010082P07LogP6) / ((1 : Rat) - (q11EdgeS001G010082P07LogY ^ 2))))) + ((q11EdgeS001G010082P07LogUp - q11EdgeS001G010082P07LogDown) / q11EdgeS001G010082P07LogDown)) + ((q11EdgeS001G010082P07LogK : Rat) * L2.hi))) = q11EdgeS001G010082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082P07LogValue : QI := ⟨((271971384399 : Rat) / 549755813888), ((543942768801 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P07LogValue_exact : logI q11EdgeS001G010082P07LogArgument = q11EdgeS001G010082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P07LogArgument q11EdgeS001G010082P07LogK q11EdgeS001G010082P07LogPositive q11EdgeS001G010082P07LogValue q11EdgeS001G010082P07LogK_exact q11EdgeS001G010082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07LogArgument = N3.frac (2510005352725966207667019457973190323609) (1530465319273567265008861088635781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1530465319273567265008861088635781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530465319273567265008861088635781640624 rfl
  have hInt7 : (0 : Int) * 1530465319273567265008861088635781640625 < (2510005352725966207667019457973190323609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2510005352725966207667019457973190323608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P07LogPositive.lo = N3.frac (271971384399) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G010082P07LogPositive.hi = N3.frac (543942768801) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082P07LogValue.lo = N3.frac (271971384399) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G010082P07LogValue.hi = N3.frac (543942768801) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271971384399 : Int) * 549755813888 = (271971384399 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G010082P07LogPositive.lo = q11EdgeS001G010082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543942768801 : Int) * 1099511627776 = (543942768801 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082P07LogPositive.hi = q11EdgeS001G010082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P07AtanMagnitude : Rat := ((49979881667999660603 : Rat) / 3466522923437500000)
def q11EdgeS001G010082P07AtanReduced : Rat := ((3466522923437500000 : Rat) / 49979881667999660603)
def q11EdgeS001G010082P07AtanRatio : Rat := ((3466522923437500000 : Rat) / 49979881667999660603)
def q11EdgeS001G010082P07AtanDown : Rat := ((38130164929 : Rat) / 549755813888)
def q11EdgeS001G010082P07AtanUp : Rat := ((76260329859 : Rat) / 1099511627776)
def q11EdgeS001G010082P07AtanIndex : Nat := 0
theorem q11EdgeS001G010082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P07AtanArgument = q11EdgeS001G010082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P07AtanArgument = N3.frac (49979881667999660603) (3466522923437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3466522923437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3466522923437499999 rfl
  have hInt5 : (0 : Int) * 3466522923437500000 ≤ (49979881667999660603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49979881667999660603 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P07AtanMagnitude = N3.frac (49979881667999660603) (3466522923437500000) := rfl
  have hInt8 : (3466522923437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3466522923437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49979881667999660603 : Int) * 3466522923437500000 = (49979881667999660603 : Int) * 3466522923437500000 := rfl
  have hBridge11 : q11EdgeS001G010082P07AtanArgument = q11EdgeS001G010082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P07AtanMagnitude = q11EdgeS001G010082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P07AtanMagnitude = N3.frac (49979881667999660603) (3466522923437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3466522923437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3466522923437499999 rfl
  have hInt5 : (1 : Int) * 3466522923437500000 < (49979881667999660603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46513358744562160602 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3466522923437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3466522923437500000 * (49979881667999660603 : Int) = (3466522923437500000 : Int) * 1 * (49979881667999660603 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P07AtanMagnitude) = N3.frac (3466522923437500000) (49979881667999660603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P07AtanReduced = N3.frac (3466522923437500000) (49979881667999660603) := rfl
  have hInt14 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3466522923437500000 : Int) * 49979881667999660603 = (3466522923437500000 : Int) * 49979881667999660603 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P07AtanMagnitude) = q11EdgeS001G010082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P07AtanIndex_exact : atIdx q11EdgeS001G010082P07AtanReduced = q11EdgeS001G010082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P07AtanReduced = N3.frac (3466522923437500000) (49979881667999660603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49979881667999660603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49979881667999660602 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3466522923437500000 : Int) * 8 < (1 : Int) * 49979881667999660603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22247698280499660602 rfl
  have hBridge13 : q11EdgeS001G010082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P07AtanIndex]
theorem q11EdgeS001G010082P07AtanRatio_exact : (q11EdgeS001G010082P07AtanReduced - (q11EdgeS001G010082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P07AtanReduced * ((q11EdgeS001G010082P07AtanIndex : Rat) / 4)) = q11EdgeS001G010082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P07AtanReduced = N3.frac (3466522923437500000) (49979881667999660603) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3466522923437500000 : Int) * 1 - (0 : Int) * 49979881667999660603) * (49979881667999660603 : Int) = (3466522923437500000 : Int) * 49979881667999660603 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P07AtanReduced - ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3466522923437500000) (49979881667999660603) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3466522923437500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49979881667999660603 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P07AtanReduced * ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P07AtanReduced * ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3466522923437500000 : Int) * 1 * (49979881667999660603 : Int) = (3466522923437500000 : Int) * 49979881667999660603 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P07AtanReduced - ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P07AtanReduced * ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3466522923437500000) (49979881667999660603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P07AtanRatio = N3.frac (3466522923437500000) (49979881667999660603) := rfl
  have hInt35 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49979881667999660603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3466522923437500000 : Int) * 49979881667999660603 = (3466522923437500000 : Int) * 49979881667999660603 := rfl
  have hBridge38 : ((q11EdgeS001G010082P07AtanReduced - ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P07AtanReduced * ((q11EdgeS001G010082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P07AtanDown_exact : rdn q11EdgeS001G010082P07AtanRatio = q11EdgeS001G010082P07AtanDown := by
  have hBridge1 : q11EdgeS001G010082P07AtanRatio = N3.frac (3466522923437500000) (49979881667999660603) := rfl
  have hInt2 : 0 < (49979881667999660603 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76260329858 : Int) * 49979881667999660603 ≤ (3466522923437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6122485783172815626 rfl
  have hInt4 : (3466522923437500000 : Int) * 1099511627776 < ((76260329858 : Int)+1) * 49979881667999660603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43857395884826844976 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P07AtanRatio) = N3.frac (76260329858) 1099511627776 := root129_rdn_cert (76260329858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76260329858 : Int) * 549755813888 = (38130164929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P07AtanRatio) = q11EdgeS001G010082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P07AtanUp_exact : rup q11EdgeS001G010082P07AtanRatio = q11EdgeS001G010082P07AtanUp := by
  have hBridge1 : q11EdgeS001G010082P07AtanRatio = N3.frac (3466522923437500000) (49979881667999660603) := rfl
  have hInt2 : 0 < (49979881667999660603 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76260329859 : Int)-1) * 49979881667999660603 < (3466522923437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6122485783172815625 rfl
  have hInt4 : (3466522923437500000 : Int) * 1099511627776 ≤ (76260329859 : Int) * 49979881667999660603 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43857395884826844977 rfl
  have hBridge5 : (rup q11EdgeS001G010082P07AtanRatio) = N3.frac (76260329859) 1099511627776 := root129_rup_cert (76260329859 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P07AtanUp = N3.frac (76260329859) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76260329859 : Int) * 1099511627776 = (76260329859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P07AtanRatio) = q11EdgeS001G010082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P07AtanH0 : Rat := ((8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G010082P07AtanH1 : Rat := ((9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G010082P07AtanH2 : Rat := ((19066147053378382357960661083305922828218426893094877240018633338057710917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G010082P07AtanH3 : Rat := ((9009339431104505601701172676729500751391303716159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G010082P07AtanH4 : Rat := ((3311460818642615556266615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G010082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P07AtanP1 : Rat := ((1453909477512741575041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G010082P07AtanP2 : Rat := ((2113852768801373199670937049889525434151681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G010082P07AtanP3 : Rat := ((3073350574626866623695383578387724877618385727535799247637793921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G010082P07AtanP4 : Rat := ((4468373528169231737293052949276290407821204939836468449786638835061474570732115125761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G010082P07AtanP5 : Rat := ((6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G010082P07AtanP6 : Rat := ((9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G010082P07AtanH6_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 6 0 = q11EdgeS001G010082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P07AtanH5_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 5 1 = q11EdgeS001G010082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1453909477512741575041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH6)) = q11EdgeS001G010082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P07AtanDown ^ 2) 5 0 q11EdgeS001G010082P07AtanH6 q11EdgeS001G010082P07AtanH5 q11EdgeS001G010082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67c0409ad02e5c59 : q11EdgeS001G010082P07AtanH4 = N3.frac (3311460818642615556266615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanH4_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 4 2 = q11EdgeS001G010082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH4 = N3.frac (3311460818642615556266615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67c0409ad02e5c59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1453909477512741575041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1453909477512741575041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH5) = N3.frac (-1453909477512741575041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1453909477512741575041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311460818642615556266615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH5)) = N3.frac (3311460818642615556266615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311460818642615556266615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311460818642615556266615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH5)) = q11EdgeS001G010082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P07AtanDown ^ 2) 4 1 q11EdgeS001G010082P07AtanH5 q11EdgeS001G010082P07AtanH4 q11EdgeS001G010082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80a50cd5a96a1a80 : q11EdgeS001G010082P07AtanH3 = N3.frac (9009339431104505601701172676729500751391303716159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanH3_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 3 3 = q11EdgeS001G010082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH3 = N3.frac (9009339431104505601701172676729500751391303716159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80a50cd5a96a1a80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P07AtanH4 = N3.frac (3311460818642615556266615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67c0409ad02e5c59
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1453909477512741575041 : Int) * (3311460818642615556266615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4814564268636600669161032243214347532825556215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH4) = N3.frac (-4814564268636600669161032243214347532825556215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4814564268636600669161032243214347532825556215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9009339431104505601701172676729500751391303716159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH4)) = N3.frac (9009339431104505601701172676729500751391303716159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9009339431104505601701172676729500751391303716159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9009339431104505601701172676729500751391303716159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH4)) = q11EdgeS001G010082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P07AtanDown ^ 2) 3 2 q11EdgeS001G010082P07AtanH4 q11EdgeS001G010082P07AtanH3 q11EdgeS001G010082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3eadcef8b9294411 : q11EdgeS001G010082P07AtanH2 = N3.frac (19066147053378382357960661083305922828218426893094877240018633338057710917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanH2_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 2 4 = q11EdgeS001G010082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH2 = N3.frac (19066147053378382357960661083305922828218426893094877240018633338057710917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3eadcef8b9294411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P07AtanH3 = N3.frac (9009339431104505601701172676729500751391303716159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80a50cd5a96a1a80
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1453909477512741575041 : Int) * (9009339431104505601701172676729500751391303716159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13098763985012092161696433385198345195209435552286858178376762062787519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH3) = N3.frac (-13098763985012092161696433385198345195209435552286858178376762062787519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13098763985012092161696433385198345195209435552286858178376762062787519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19066147053378382357960661083305922828218426893094877240018633338057710917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH3)) = N3.frac (19066147053378382357960661083305922828218426893094877240018633338057710917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19066147053378382357960661083305922828218426893094877240018633338057710917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19066147053378382357960661083305922828218426893094877240018633338057710917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH3)) = q11EdgeS001G010082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P07AtanDown ^ 2) 2 3 q11EdgeS001G010082P07AtanH3 q11EdgeS001G010082P07AtanH2 q11EdgeS001G010082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f581d8fb05b4156 : q11EdgeS001G010082P07AtanH1 = N3.frac (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanH1_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 1 5 = q11EdgeS001G010082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH1 = N3.frac (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f581d8fb05b4156
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P07AtanH2 = N3.frac (19066147053378382357960661083305922828218426893094877240018633338057710917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3eadcef8b9294411
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1453909477512741575041 : Int) * (19066147053378382357960661083305922828218426893094877240018633338057710917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-27720451900558461247281164412565044518749286068087021364559474149885947729096642512337640422597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH2) = N3.frac (-27720451900558461247281164412565044518749286068087021364559474149885947729096642512337640422597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-27720451900558461247281164412565044518749286068087021364559474149885947729096642512337640422597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH2)) = N3.frac (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH2)) = q11EdgeS001G010082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P07AtanDown ^ 2) 1 4 q11EdgeS001G010082P07AtanH2 q11EdgeS001G010082P07AtanH1 q11EdgeS001G010082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b9173e3871478019 : q11EdgeS001G010082P07AtanH0 = N3.frac (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanH0_exact : hsum (-q11EdgeS001G010082P07AtanDown ^ 2) 0 6 = q11EdgeS001G010082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge8 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (-1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P07AtanH0 = N3.frac (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9173e3871478019
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P07AtanH1 = N3.frac (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f581d8fb05b4156
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1453909477512741575041 : Int) * (9609252307820735074558383173969593910036421508158217468044944654891769455695277714036573337748283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-13970983002151751105285102750839190251775000939553101613985902751280002030261375948685321863198769101253552085813404603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH1) = N3.frac (-13970983002151751105285102750839190251775000939553101613985902751280002030261375948685321863198769101253552085813404603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-13970983002151751105285102750839190251775000939553101613985902751280002030261375948685321863198769101253552085813404603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH1)) = N3.frac (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P07AtanDown ^ 2)) * q11EdgeS001G010082P07AtanH1)) = q11EdgeS001G010082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P07AtanDown ^ 2) 0 5 q11EdgeS001G010082P07AtanH1 q11EdgeS001G010082P07AtanH0 q11EdgeS001G010082P07AtanH1_exact hBridge33
theorem q11EdgeS001G010082P07AtanP0_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3041ca88553a5b5 : q11EdgeS001G010082P07AtanP1 = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanP1_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP1 = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e3041ca88553a5b5
  have hBridge2 : q11EdgeS001G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge10 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1453909477512741575041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07AtanP0 * (q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1453909477512741575041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1453909477512741575041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P07AtanP0 * (q11EdgeS001G010082P07AtanDown ^ 2)) = q11EdgeS001G010082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07AtanDown ^ 2) 0 q11EdgeS001G010082P07AtanP0 q11EdgeS001G010082P07AtanP1 q11EdgeS001G010082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30daf47cfa375c5d : q11EdgeS001G010082P07AtanP2 = N3.frac (2113852768801373199670937049889525434151681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanP2_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP2 = N3.frac (2113852768801373199670937049889525434151681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_30daf47cfa375c5d
  have hBridge2 : q11EdgeS001G010082P07AtanP1 = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e3041ca88553a5b5
  have hBridge3 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge10 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1453909477512741575041 : Int) * (1453909477512741575041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2113852768801373199670937049889525434151681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07AtanP1 * (q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (2113852768801373199670937049889525434151681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2113852768801373199670937049889525434151681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2113852768801373199670937049889525434151681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P07AtanP1 * (q11EdgeS001G010082P07AtanDown ^ 2)) = q11EdgeS001G010082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07AtanDown ^ 2) 1 q11EdgeS001G010082P07AtanP1 q11EdgeS001G010082P07AtanP2 q11EdgeS001G010082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_314743f62b1e0fb1 : q11EdgeS001G010082P07AtanP3 = N3.frac (3073350574626866623695383578387724877618385727535799247637793921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanP3_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP3 = N3.frac (3073350574626866623695383578387724877618385727535799247637793921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_314743f62b1e0fb1
  have hBridge2 : q11EdgeS001G010082P07AtanP2 = N3.frac (2113852768801373199670937049889525434151681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_30daf47cfa375c5d
  have hBridge3 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge10 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2113852768801373199670937049889525434151681 : Int) * (1453909477512741575041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3073350574626866623695383578387724877618385727535799247637793921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07AtanP2 * (q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (3073350574626866623695383578387724877618385727535799247637793921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3073350574626866623695383578387724877618385727535799247637793921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3073350574626866623695383578387724877618385727535799247637793921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P07AtanP2 * (q11EdgeS001G010082P07AtanDown ^ 2)) = q11EdgeS001G010082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07AtanDown ^ 2) 2 q11EdgeS001G010082P07AtanP2 q11EdgeS001G010082P07AtanP3 q11EdgeS001G010082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1013fd964fe27fb8 : q11EdgeS001G010082P07AtanP4 = N3.frac (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanP4_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP4 = N3.frac (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1013fd964fe27fb8
  have hBridge2 : q11EdgeS001G010082P07AtanP3 = N3.frac (3073350574626866623695383578387724877618385727535799247637793921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_314743f62b1e0fb1
  have hBridge3 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge10 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3073350574626866623695383578387724877618385727535799247637793921 : Int) * (1453909477512741575041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07AtanP3 * (q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P07AtanP3 * (q11EdgeS001G010082P07AtanDown ^ 2)) = q11EdgeS001G010082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07AtanDown ^ 2) 3 q11EdgeS001G010082P07AtanP3 q11EdgeS001G010082P07AtanP4 q11EdgeS001G010082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0562eed0c7821812 : q11EdgeS001G010082P07AtanP5 = N3.frac (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanP5_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP5 = N3.frac (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0562eed0c7821812
  have hBridge2 : q11EdgeS001G010082P07AtanP4 = N3.frac (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1013fd964fe27fb8
  have hBridge3 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge10 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4468373528169231737293052949276290407821204939836468449786638835061474570732115125761 : Int) * (1453909477512741575041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07AtanP4 * (q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P07AtanP4 * (q11EdgeS001G010082P07AtanDown ^ 2)) = q11EdgeS001G010082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07AtanDown ^ 2) 4 q11EdgeS001G010082P07AtanP4 q11EdgeS001G010082P07AtanP5 q11EdgeS001G010082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89cd9ae5c7493425 : q11EdgeS001G010082P07AtanP6 = N3.frac (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanP6_exact : (q11EdgeS001G010082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P07AtanP6 = N3.frac (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_89cd9ae5c7493425
  have hBridge2 : q11EdgeS001G010082P07AtanP5 = N3.frac (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0562eed0c7821812
  have hBridge3 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38130164929 : Int) * (38130164929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1453909477512741575041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P07AtanDown ^ 2) = (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanDown) := pow_two q11EdgeS001G010082P07AtanDown
  have hBridge10 : (q11EdgeS001G010082P07AtanDown ^ 2) = N3.frac (1453909477512741575041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6496610621672293363364546071390163622334780208371421155326493308186822572668766895056118807061034933731201 : Int) * (1453909477512741575041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P07AtanP5 * (q11EdgeS001G010082P07AtanDown ^ 2)) = N3.frac (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P07AtanP5 * (q11EdgeS001G010082P07AtanDown ^ 2)) = q11EdgeS001G010082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P07AtanDown ^ 2) 5 q11EdgeS001G010082P07AtanP5 q11EdgeS001G010082P07AtanP6 q11EdgeS001G010082P07AtanP5_exact hBridge19
def q11EdgeS001G010082P07AtanSeries : QI := ⟨((1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Rat) / (45045 * 2 ^ 507)), ((1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G010082P07AtanShifted : QI := ⟨((1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Rat) / (45045 * 2 ^ 507)), ((1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G010082P07AtanPositive : QI := ⟨((540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971 : Rat) / (859165191650390625 * 2 ^ 507)), ((540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G010082P07AtanValue : QI := ⟨((412742607529 : Rat) / 274877906944), ((825485215059 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c29c21a141700940 : q11EdgeS001G010082P07AtanSeries.lo = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f614e28d799cbdb4 : q11EdgeS001G010082P07AtanSeries.hi = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanSeries_exact : atser q11EdgeS001G010082P07AtanRatio = q11EdgeS001G010082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P07AtanRatio q11EdgeS001G010082P07AtanDown q11EdgeS001G010082P07AtanUp q11EdgeS001G010082P07AtanH0 q11EdgeS001G010082P07AtanP6 q11EdgeS001G010082P07AtanSeries
    q11EdgeS001G010082P07AtanDown_exact q11EdgeS001G010082P07AtanUp_exact q11EdgeS001G010082P07AtanH0_exact q11EdgeS001G010082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07AtanDown = N3.frac (38130164929) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082P07AtanUp = N3.frac (76260329859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P07AtanH0 = N3.frac (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9173e3871478019
  have hBridge7 : q11EdgeS001G010082P07AtanP6 = N3.frac (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_89cd9ae5c7493425
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38130164929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38130164929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38130164929 : Int) * (8723817911110287959009714829857008607162707979678864351470227642574251258016960049238542362820080123404024271044626111557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (332640615761199541385723217975704911677686626003419478176978403644531062596872420156669581157883012658390118357250592752808362984453 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanH0) = N3.frac (332640615761199541385723217975704911677686626003419478176978403644531062596872420156669581157883012658390118357250592752808362984453) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38130164929 : Int) * (9445483754559291271904260007479426134795787135813881043522394306663557110355699396417350796982326720796757148632736059664554241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) = N3.frac (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) / (13 : Rat)) = N3.frac (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((332640615761199541385723217975704911677686626003419478176978403644531062596872420156669581157883012658390118357250592752808362984453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanH0) - ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) / (13 : Rat))) = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((332640615761199541385723217975704911677686626003419478176978403644531062596872420156669581157883012658390118357250592752808362984453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (360157853395535931907059617982889292094036349222959806837095522018052036331673471840539337606185713362144084365725992803535037624596413889 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1306947944400226294123427376429753304564014016508206871427582513181440464902986136852000669113264366629851306725744584111880374352495778902937711731450141001 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanH0) + ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) / (13 : Rat))) = N3.frac (1306947944400226294123427376429753304564014016508206871427582513181440464902986136852000669113264366629851306725744584111880374352495778902937711731450141001) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76260329859 : Int) * 549755813888 - (38130164929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G010082P07AtanUp - q11EdgeS001G010082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1306947944400226294123427376429753304564014016508206871427582513181440464902986136852000669113264366629851306725744584111880374352495778902937711731450141001 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanH0) + ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P07AtanUp - q11EdgeS001G010082P07AtanDown)) = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P07AtanSeries.lo = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c29c21a141700940
  have hBridge52 : q11EdgeS001G010082P07AtanSeries.hi = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f614e28d799cbdb4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanH0) - ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) / (13 : Rat))) = q11EdgeS001G010082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanH0) + ((q11EdgeS001G010082P07AtanDown * q11EdgeS001G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P07AtanUp - q11EdgeS001G010082P07AtanDown)) = q11EdgeS001G010082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_109e3d2e5f3bd10c : q11EdgeS001G010082P07AtanShifted.lo = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eb4605e4057986a : q11EdgeS001G010082P07AtanShifted.hi = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanShifted_exact : atanS q11EdgeS001G010082P07AtanReduced = q11EdgeS001G010082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P07AtanReduced q11EdgeS001G010082P07AtanRatio q11EdgeS001G010082P07AtanIndex q11EdgeS001G010082P07AtanSeries q11EdgeS001G010082P07AtanShifted
    q11EdgeS001G010082P07AtanIndex_exact q11EdgeS001G010082P07AtanRatio_exact q11EdgeS001G010082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07AtanSeries.lo = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c29c21a141700940
  have hBridge5 : q11EdgeS001G010082P07AtanSeries.hi = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f614e28d799cbdb4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P07AtanSeries.lo) = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P07AtanSeries.hi) = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P07AtanShifted.lo = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_109e3d2e5f3bd10c
  have hBridge17 : q11EdgeS001G010082P07AtanShifted.hi = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eb4605e4057986a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P07AtanSeries.lo) = q11EdgeS001G010082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P07AtanSeries.hi) = q11EdgeS001G010082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b8e7f45132abfd5b : q11EdgeS001G010082P07AtanPositive.lo = N3.frac (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_536aa262d1b4172c : q11EdgeS001G010082P07AtanPositive.hi = N3.frac (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P07AtanPositive_exact : atanP q11EdgeS001G010082P07AtanMagnitude = q11EdgeS001G010082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P07AtanMagnitude q11EdgeS001G010082P07AtanReduced q11EdgeS001G010082P07AtanShifted q11EdgeS001G010082P07AtanPositive
    q11EdgeS001G010082P07AtanReduced_exact q11EdgeS001G010082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07AtanMagnitude = N3.frac (49979881667999660603) (3466522923437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3466522923437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3466522923437499999 rfl
  have hInt7 : (1 : Int) * 3466522923437500000 < (49979881667999660603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46513358744562160602 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P07AtanShifted.lo = N3.frac (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_109e3d2e5f3bd10c
  have hBridge24 : q11EdgeS001G010082P07AtanShifted.hi = N3.frac (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eb4605e4057986a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1306947944417391719349133415255752333765189941342489781991101022152442750699656653206387429655051376934110949772728764301377903811519882182292392006306322761 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P07AtanShifted.hi) = N3.frac (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1306947944400223798229503345365745188640861395085412659755682398069979083831018551751388890616104511692241695858750984453375719871365650405126973278301890231 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P07AtanShifted.lo) = N3.frac (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P07AtanPositive.lo = N3.frac (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e7f45132abfd5b
  have hBridge46 : q11EdgeS001G010082P07AtanPositive.hi = N3.frac (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_536aa262d1b4172c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P07AtanShifted.hi) = q11EdgeS001G010082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P07AtanShifted.lo) = q11EdgeS001G010082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P07AtanValue_exact : atanI q11EdgeS001G010082P07AtanArgument = q11EdgeS001G010082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P07AtanArgument q11EdgeS001G010082P07AtanMagnitude q11EdgeS001G010082P07AtanPositive q11EdgeS001G010082P07AtanValue
    q11EdgeS001G010082P07AtanMagnitude_exact q11EdgeS001G010082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07AtanArgument = N3.frac (49979881667999660603) (3466522923437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3466522923437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3466522923437499999 rfl
  have hInt7 : (0 : Int) * 3466522923437500000 ≤ (49979881667999660603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49979881667999660603 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P07AtanPositive.lo = N3.frac (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e7f45132abfd5b
  have hBridge10 : q11EdgeS001G010082P07AtanPositive.hi = N3.frac (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_536aa262d1b4172c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650970430116 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86173038475812635894814856222420448258052963384416065609575438882735433557068273219797511018583129370459628567231793715679930966688363239637968909200465742201263275114496 rfl
  have hInt13 : (540535153732529532451939896171797899076547318658645176164727408523340362675795773737576068561569298419357974767771209650873479690111869810844429705168167223790372796194971 : Int) * 1099511627776 < ((1650970430116 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273812019953586071465400304650624482922607781156623615645978417747856233579280763217499611317404059982230045960419435284833231438363901238113943994274734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P07AtanPositive.lo) = N3.frac (1650970430116) 1099511627776 := root129_rdn_cert (1650970430116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650970430118 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86225383144197119678015552979836329044186917166073731479603251124636165567932071463898819994070309546842654422850124278217276962902044601067884708710207210190240871350271 rfl
  have hInt17 : (540535153732856984562497414044549582118435837743365417953111688810118430704659566379169398201552245712633580365298194926402838858727799138852622552868561918104486364618597 : Int) * 1099511627776 ≤ (1650970430118 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273759675285201587682199607893208602136473827374965949775950605505955501568416964973398302341916879805847020104801104722295885442150219876684028194764992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G010082P07AtanPositive.hi) = N3.frac (1650970430118) 1099511627776 := root129_rup_cert (1650970430118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P07AtanValue.lo = N3.frac (412742607529) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G010082P07AtanValue.hi = N3.frac (825485215059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650970430116 : Int) * 274877906944 = (412742607529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P07AtanPositive.lo) = q11EdgeS001G010082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650970430118 : Int) * 549755813888 = (825485215059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P07AtanPositive.hi) = q11EdgeS001G010082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P07 : EV := ⟨⟨((-455472623259 : Rat) / 549755813888), ((-910945246515 : Rat) / 1099511627776)⟩, ⟨((271971384399 : Rat) / 1099511627776), ((543942768801 : Rat) / 2199023255552)⟩, ⟨((412742607529 : Rat) / 274877906944), ((825485215059 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082P07AtU_exact : edge q11EdgeS001G010082P07U q11EdgeS001G010082Y = q11EdgeS001G010082P07 := by
  refine q11Edge082_exact q11EdgeS001G010082P07U q11EdgeS001G010082Y q11EdgeS001G010082P07LogArgument q11EdgeS001G010082P07AtanArgument q11EdgeS001G010082P07LogValue q11EdgeS001G010082P07AtanValue q11EdgeS001G010082P07
    q11EdgeS001G010082P07LogArgument_exact q11EdgeS001G010082P07AtanArgument_exact q11EdgeS001G010082P07LogValue_exact q11EdgeS001G010082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P07U = N3.frac (49979881667999660603) (39121162038896125625) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (39121162038896125625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39121162038896125624 rfl
  have hInt18 : (0 : Int) * 39121162038896125625 ≤ (49979881667999660603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49979881667999660603 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P07LogValue.lo = N3.frac (271971384399) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G010082P07LogValue.hi = N3.frac (543942768801) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271971384399 : Int) * (1099511627776 : Int) = (271971384399 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) = N3.frac (271971384399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543942768801 : Int) * (2199023255552 : Int) = (543942768801 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) = N3.frac (543942768801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P07AtanValue.lo = N3.frac (412742607529) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G010082P07AtanValue.hi = N3.frac (825485215059) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271971384399 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827540243377 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827540243377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49979881667999660603 : Int) * (-827540243377 : Int) * (43014172553875338112123535360000 : Int) = (-41360363439490099848160018576331 : Int) * 39121162038896125625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) - (1 : Rat))) = N3.frac (-41360363439490099848160018576331) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (412742607529 : Int) * (537677156923441726401544192 : Int) = (71539085523932288903046875 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.lo) = N3.frac (71539085523932288903046875) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41360363439490099848160018576331 : Int) * 537677156923441726401544192 + (71539085523932288903046875 : Int) * 43014172553875338112123535360000) * (43014172553875338112123535360000 : Int) = (-35637236597575516735916268576331 : Int) * 43014172553875338112123535360000 * 537677156923441726401544192 := rfl
  have hBridge57 : ((q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.lo)) = N3.frac (-35637236597575516735916268576331) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543942768801 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655080486751 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655080486751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39121162038896125625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86028345107750676224247070720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49979881667999660603 : Int) * (-1655080486751 : Int) * (86028345107750676224247070720000 : Int) = (-82720726878830260051316038170853 : Int) * 39121162038896125625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82720726878830260051316038170853) (86028345107750676224247070720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (825485215059 : Int) * (1075354313846883452803088384 : Int) = (143078171048037903952265625 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.hi) = N3.frac (143078171048037903952265625) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86028345107750676224247070720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86028345107750676224247070720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82720726878830260051316038170853 : Int) * 1075354313846883452803088384 + (143078171048037903952265625 : Int) * 86028345107750676224247070720000) * (86028345107750676224247070720000 : Int) = (-71274473194987227735134788170853 : Int) * 86028345107750676224247070720000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.hi)) = N3.frac (-71274473194987227735134788170853) (86028345107750676224247070720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43014172553875338112123535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-910945246518 : Int) * 43014172553875338112123535360000 ≤ (-35637236597575516735916268576331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19063251397347857783193960710144 rfl
  have hInt80 : (-35637236597575516735916268576331 : Int) * 1099511627776 < ((-910945246518 : Int)+1) * 43014172553875338112123535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23950921156527480328929574649855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.lo))) = N3.frac (-910945246518) 1099511627776 := root129_rdn_cert (-910945246518 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86028345107750676224247070720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-910945246515 : Int)-1) * 86028345107750676224247070720000 < (-71274473194987227735134788170853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46176124774783205021753983107071 rfl
  have hInt84 : (-71274473194987227735134788170853 : Int) * 1099511627776 ≤ (-910945246515 : Int) * 86028345107750676224247070720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39852220332967471202493087612928 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.hi))) = N3.frac (-910945246515) 1099511627776 := root129_rup_cert (-910945246515 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P07.g.lo = N3.frac (-455472623259) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-910945246518 : Int) * 549755813888 = (-455472623259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.lo))) = q11EdgeS001G010082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P07.g.hi = N3.frac (-910945246515) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-910945246515 : Int) * 1099511627776 = (-910945246515 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P07AtanValue.hi))) = q11EdgeS001G010082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P07.l.lo = N3.frac (271971384399) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271971384399 : Int) * 1099511627776 = (271971384399 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.lo) = q11EdgeS001G010082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P07.l.hi = N3.frac (543942768801) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543942768801 : Int) * 2199023255552 = (543942768801 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P07LogValue.hi) = q11EdgeS001G010082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P07.a.lo = N3.frac (412742607529) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412742607529 : Int) * 274877906944 = (412742607529 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G010082P07AtanValue.lo = q11EdgeS001G010082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P07.a.hi = N3.frac (825485215059) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825485215059 : Int) * 549755813888 = (825485215059 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082P07AtanValue.hi = q11EdgeS001G010082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P07_exact : edge (q11EdgeS001G010082X - pinnedEdge 7) q11EdgeS001G010082Y = q11EdgeS001G010082P07 := by
  rw [q11EdgeS001G010082P07U_exact]
  exact q11EdgeS001G010082P07AtU_exact

end Li2Lean.P0.Q11Data
end
