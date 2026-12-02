/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G014.Coordinates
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
def q11EdgeS002G014082P06U : Rat := ((109401271232807911521 : Rat) / 78536866429483645000)
def q11EdgeS002G014082P06LogArgument : Rat := ((12137377892889965044619472548769764533441 : Rat) / 6168039388562555137569341322486025000000)
def q11EdgeS002G014082P06AtanArgument : Rat := ((109401271232807911521 : Rat) / 12989986356250000000)
theorem q11EdgeS002G014082P06U_exact : q11EdgeS002G014082X - pinnedEdge 6 = q11EdgeS002G014082P06U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (32 : Int) * 78536866429483645000) * (78536866429483645000 : Int) = (109401271232807911521 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 6) = N3.frac (109401271232807911521) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P06U = N3.frac (109401271232807911521) (78536866429483645000) := rfl
  have hInt9 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109401271232807911521 : Int) * 78536866429483645000 = (109401271232807911521 : Int) * 78536866429483645000 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 6) = q11EdgeS002G014082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P06LogArgument_exact : q11EdgeS002G014082P06U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P06LogArgument := by
  have hBridge1 : q11EdgeS002G014082P06U = N3.frac (109401271232807911521) (78536866429483645000) := rfl
  have hInt2 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109401271232807911521 : Int) * (109401271232807911521 : Int) * (6168039388562555137569341322486025000000 : Int) = (11968638147354403892705410048769764533441 : Int) * 78536866429483645000 * 78536866429483645000 := rfl
  have hBridge6 : (q11EdgeS002G014082P06U * q11EdgeS002G014082P06U) = N3.frac (11968638147354403892705410048769764533441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06U ^ 2) = (q11EdgeS002G014082P06U * q11EdgeS002G014082P06U) := pow_two q11EdgeS002G014082P06U
  have hBridge8 : (q11EdgeS002G014082P06U ^ 2) = N3.frac (11968638147354403892705410048769764533441) (6168039388562555137569341322486025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt10 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2597997271250000 : Int) * (2597997271250000 : Int) * (246721575542502205502773652899441 : Int) = (6749589821422446076562500000000 : Int) * 15707373285896729 * 15707373285896729 := rfl
  have hBridge14 : (q11EdgeS002G014082Y * q11EdgeS002G014082Y) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G014082Y ^ 2) = (q11EdgeS002G014082Y * q11EdgeS002G014082Y) := pow_two q11EdgeS002G014082Y
  have hBridge16 : (q11EdgeS002G014082Y ^ 2) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := hBridge15.trans hBridge14
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11968638147354403892705410048769764533441 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 6168039388562555137569341322486025000000) * (6168039388562555137569341322486025000000 : Int) = (12137377892889965044619472548769764533441 : Int) * 6168039388562555137569341322486025000000 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P06U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (12137377892889965044619472548769764533441) (6168039388562555137569341322486025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P06LogArgument = N3.frac (12137377892889965044619472548769764533441) (6168039388562555137569341322486025000000) := rfl
  have hInt23 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12137377892889965044619472548769764533441 : Int) * 6168039388562555137569341322486025000000 = (12137377892889965044619472548769764533441 : Int) * 6168039388562555137569341322486025000000 := rfl
  have hBridge26 : ((q11EdgeS002G014082P06U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P06AtanArgument_exact : q11EdgeS002G014082P06U / q11EdgeS002G014082Y = q11EdgeS002G014082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P06U = N3.frac (109401271232807911521) (78536866429483645000) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109401271232807911521 : Int) * 15707373285896729 * (12989986356250000000 : Int) = (109401271232807911521 : Int) * 78536866429483645000 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P06U / q11EdgeS002G014082Y) = N3.frac (109401271232807911521) (12989986356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P06AtanArgument = N3.frac (109401271232807911521) (12989986356250000000) := rfl
  have hInt10 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109401271232807911521 : Int) * 12989986356250000000 = (109401271232807911521 : Int) * 12989986356250000000 := rfl
  have hBridge13 : (q11EdgeS002G014082P06U / q11EdgeS002G014082Y) = q11EdgeS002G014082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P06LogK : Int := 1
def q11EdgeS002G014082P06LogDown : Rat := ((1081801467471 : Rat) / 1099511627776)
def q11EdgeS002G014082P06LogUp : Rat := ((67612591717 : Rat) / 68719476736)
def q11EdgeS002G014082P06LogY : Rat := ((-17710160305 : Rat) / 2181313095247)
theorem q11EdgeS002G014082P06LogK_exact : logRed q11EdgeS002G014082P06LogArgument = q11EdgeS002G014082P06LogK := by
  have hBridge1 : q11EdgeS002G014082P06LogArgument = N3.frac (12137377892889965044619472548769764533441) (6168039388562555137569341322486025000000) := rfl
  have hInt2 : (6168039388562555137569341322486025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-82016552052608611155945230113080323839 : Int) * 12137377892889965044619472548769764533441 + (161390974185458544723333188628165545561 : Int) * 6168039388562555137569341322486025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P06LogArgument.num = (12137377892889965044619472548769764533441 : Int) ∧ q11EdgeS002G014082P06LogArgument.den = (6168039388562555137569341322486025000000 : Nat) := N3.canonical hInt2 (-82016552052608611155945230113080323839) (161390974185458544723333188628165545561) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12137377892889965044619472548769764533441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12137377892889965044619472548769764533441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12137377892889965044619472548769764533441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6168039388562555137569341322486025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6168039388562555137569341322486025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6168039388562555137569341322486025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12336078777125110275138682644972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12137377892889965044619472548769764533441 : Int) * 1 * (12336078777125110275138682644972050000000 : Int) = (12137377892889965044619472548769764533441 : Int) * 6168039388562555137569341322486025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P06LogArgument / pow2z (1 : Int)) = N3.frac (12137377892889965044619472548769764533441) (12336078777125110275138682644972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12336078777125110275138682644972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12336078777125110275138682644972049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12137377892889965044619472548769764533441 : Int) * 3 ≤ (4 : Int) * 12336078777125110275138682644972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12932181429830545966696312933578906399677 rfl
  have hBridge42 : (q11EdgeS002G014082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12336078777125110275138682644972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12336078777125110275138682644972049999999 rfl
  have hInt45 : (2 : Int) * 12336078777125110275138682644972050000000 ≤ (12137377892889965044619472548769764533441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11739976124419674583581052356365193600323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G014082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12137377892889965044619472548769764533441 : Int) - (Nat.log2 6168039388562555137569341322486025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G014082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G014082P06LogDown_exact : rdn (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK) = q11EdgeS002G014082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogArgument = N3.frac (12137377892889965044619472548769764533441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12336078777125110275138682644972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12137377892889965044619472548769764533441 : Int) * 1 * (12336078777125110275138682644972050000000 : Int) = (12137377892889965044619472548769764533441 : Int) * 6168039388562555137569341322486025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK) = N3.frac (12137377892889965044619472548769764533441) (12336078777125110275138682644972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12336078777125110275138682644972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081801467471 : Int) * 12336078777125110275138682644972050000000 ≤ (12137377892889965044619472548769764533441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12079000857569279235867958636761546457216 rfl
  have hInt18 : (12137377892889965044619472548769764533441 : Int) * 1099511627776 < ((1081801467471 : Int)+1) * 12336078777125110275138682644972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257077919555831039270724008210503542783 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK)) = N3.frac (1081801467471) 1099511627776 := root129_rdn_cert (1081801467471 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P06LogDown = N3.frac (1081801467471) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081801467471 : Int) * 1099511627776 = (1081801467471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK)) = q11EdgeS002G014082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P06LogUp_exact : rup (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK) = q11EdgeS002G014082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogArgument = N3.frac (12137377892889965044619472548769764533441) (6168039388562555137569341322486025000000) := rfl
  have hInt10 : (6168039388562555137569341322486025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12336078777125110275138682644972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12137377892889965044619472548769764533441 : Int) * 1 * (12336078777125110275138682644972050000000 : Int) = (12137377892889965044619472548769764533441 : Int) * 6168039388562555137569341322486025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK) = N3.frac (12137377892889965044619472548769764533441) (12336078777125110275138682644972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12336078777125110275138682644972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081801467472 : Int)-1) * 12336078777125110275138682644972050000000 < (12137377892889965044619472548769764533441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12079000857569279235867958636761546457215 rfl
  have hInt18 : (12137377892889965044619472548769764533441 : Int) * 1099511627776 ≤ (1081801467472 : Int) * 12336078777125110275138682644972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257077919555831039270724008210503542784 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK)) = N3.frac (1081801467472) 1099511627776 := root129_rup_cert (1081801467472 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P06LogUp = N3.frac (67612591717) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081801467472 : Int) * 68719476736 = (67612591717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P06LogArgument / pow2z q11EdgeS002G014082P06LogK)) = q11EdgeS002G014082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P06LogY_exact : logCoordinate q11EdgeS002G014082P06LogDown = q11EdgeS002G014082P06LogY := by
  have hBridge1 : q11EdgeS002G014082P06LogDown = N3.frac (1081801467471) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081801467471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-17710160305 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P06LogDown - (1 : Rat)) = N3.frac (-17710160305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081801467471 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181313095247 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P06LogDown + (1 : Rat)) = N3.frac (2181313095247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17710160305 : Int) * 1099511627776 * (2181313095247 : Int) = (-17710160305 : Int) * 1099511627776 * (2181313095247 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P06LogDown - (1 : Rat)) / (q11EdgeS002G014082P06LogDown + (1 : Rat))) = N3.frac (-17710160305) (2181313095247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P06LogDown = ((q11EdgeS002G014082P06LogDown - (1 : Rat)) / (q11EdgeS002G014082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P06LogDown = N3.frac (-17710160305) (2181313095247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt23 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17710160305 : Int) * 2181313095247 = (-17710160305 : Int) * 2181313095247 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P06LogDown = q11EdgeS002G014082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P06LogH0 : Rat := ((1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732 : Rat) / 1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957)
def q11EdgeS002G014082P06LogH1 : Rat := ((118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151 : Rat) / 355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773)
def q11EdgeS002G014082P06LogH2 : Rat := ((74655485392332043372236266710385933479754210957296903797144337274950175839072 : Rat) / 373259851186783823009596837585278012987427263254994534543882781450634909570985)
def q11EdgeS002G014082P06LogH3 : Rat := ((2241452232085448535117537572694936434609205615900719 : Rat) / 15689361185472449082629992821026396016512034976790133)
def q11EdgeS002G014082P06LogH4 : Rat := ((52342217862458783813138324 : Rat) / 471054555130108721705109891)
def q11EdgeS002G014082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P06LogP1 : Rat := ((313649778028797693025 : Rat) / 4758126819496047693991009)
def q11EdgeS002G014082P06LogP2 : Rat := ((98376183257514064049236104023562133650625 : Rat) / 22639770830407574433809513450254539706366572838081)
def q11EdgeS002G014082P06LogP3 : Rat := ((30855668042039610147341719637685259798142370503134721349390625 : Rat) / 107722900775406586727156374483485718033889542064933487602852173578826813729)
def q11EdgeS002G014082P06LogP4 : Rat := ((9677873432315990446276237142412044031461353653936231106323318472169914989562890625 : Rat) / 512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561)
def q11EdgeS002G014082P06LogP5 : Rat := ((3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625 : Rat) / 2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049)
def q11EdgeS002G014082P06LogP6 : Rat := ((952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625 : Rat) / 11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441)
theorem q11EdgeS002G014082P06LogH6_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 6 0 = q11EdgeS002G014082P06LogH6 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P06LogH5_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 5 1 = q11EdgeS002G014082P06LogH5 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (313649778028797693025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4758126819496047693991009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH6)) = q11EdgeS002G014082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 5 0 q11EdgeS002G014082P06LogH6 q11EdgeS002G014082P06LogH5 q11EdgeS002G014082P06LogH6_exact hBridge32
theorem q11EdgeS002G014082P06LogH4_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 4 2 = q11EdgeS002G014082P06LogH4 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH4 = N3.frac (52342217862458783813138324) (471054555130108721705109891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52339395014456524633901099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (313649778028797693025 : Int) * (1 : Int) * (52339395014456524633901099 : Int) = (313649778028797693025 : Int) * 4758126819496047693991009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH5) = N3.frac (313649778028797693025) (52339395014456524633901099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52339395014456524633901099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471054555130108721705109891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52339395014456524633901099 + (313649778028797693025 : Int) * 9) * (471054555130108721705109891 : Int) = (52342217862458783813138324 : Int) * 9 * 52339395014456524633901099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH5)) = N3.frac (52342217862458783813138324) (471054555130108721705109891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471054555130108721705109891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471054555130108721705109891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52342217862458783813138324 : Int) * 471054555130108721705109891 = (52342217862458783813138324 : Int) * 471054555130108721705109891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH5)) = q11EdgeS002G014082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 4 1 q11EdgeS002G014082P06LogH5 q11EdgeS002G014082P06LogH4 q11EdgeS002G014082P06LogH5_exact hBridge32
theorem q11EdgeS002G014082P06LogH3_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 3 3 = q11EdgeS002G014082P06LogH3 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH3 = N3.frac (2241452232085448535117537572694936434609205615900719) (15689361185472449082629992821026396016512034976790133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P06LogH4 = N3.frac (52342217862458783813138324) (471054555130108721705109891) := rfl
  have hInt19 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471054555130108721705109891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2241337312210349868947141831575199430930290710970019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (313649778028797693025 : Int) * (52342217862458783813138324 : Int) * (2241337312210349868947141831575199430930290710970019 : Int) = (16417125014095167199391588533857668416414990100 : Int) * 4758126819496047693991009 * 471054555130108721705109891 := rfl
  have hBridge23 : ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH4) = N3.frac (16417125014095167199391588533857668416414990100) (2241337312210349868947141831575199430930290710970019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2241337312210349868947141831575199430930290710970019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15689361185472449082629992821026396016512034976790133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2241337312210349868947141831575199430930290710970019 + (16417125014095167199391588533857668416414990100 : Int) * 7) * (15689361185472449082629992821026396016512034976790133 : Int) = (2241452232085448535117537572694936434609205615900719 : Int) * 7 * 2241337312210349868947141831575199430930290710970019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH4)) = N3.frac (2241452232085448535117537572694936434609205615900719) (15689361185472449082629992821026396016512034976790133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15689361185472449082629992821026396016512034976790133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15689361185472449082629992821026396016512034976790133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2241452232085448535117537572694936434609205615900719 : Int) * 15689361185472449082629992821026396016512034976790133 = (2241452232085448535117537572694936434609205615900719 : Int) * 15689361185472449082629992821026396016512034976790133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH4)) = q11EdgeS002G014082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 3 2 q11EdgeS002G014082P06LogH4 q11EdgeS002G014082P06LogH3 q11EdgeS002G014082P06LogH4_exact hBridge32
theorem q11EdgeS002G014082P06LogH2_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 2 4 = q11EdgeS002G014082P06LogH2 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH2 = N3.frac (74655485392332043372236266710385933479754210957296903797144337274950175839072) (373259851186783823009596837585278012987427263254994534543882781450634909570985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P06LogH3 = N3.frac (2241452232085448535117537572694936434609205615900719) (15689361185472449082629992821026396016512034976790133) := rfl
  have hInt19 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15689361185472449082629992821026396016512034976790133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74651970237356764601919367517055602597485452650998906908776556290126981914197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (313649778028797693025 : Int) * (2241452232085448535117537572694936434609205615900719 : Int) * (74651970237356764601919367517055602597485452650998906908776556290126981914197 : Int) = (703030995055754063379838666066176453751661259599377673556196964638784975 : Int) * 4758126819496047693991009 * 15689361185472449082629992821026396016512034976790133 := rfl
  have hBridge23 : ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH3) = N3.frac (703030995055754063379838666066176453751661259599377673556196964638784975) (74651970237356764601919367517055602597485452650998906908776556290126981914197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74651970237356764601919367517055602597485452650998906908776556290126981914197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373259851186783823009596837585278012987427263254994534543882781450634909570985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74651970237356764601919367517055602597485452650998906908776556290126981914197 + (703030995055754063379838666066176453751661259599377673556196964638784975 : Int) * 5) * (373259851186783823009596837585278012987427263254994534543882781450634909570985 : Int) = (74655485392332043372236266710385933479754210957296903797144337274950175839072 : Int) * 5 * 74651970237356764601919367517055602597485452650998906908776556290126981914197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH3)) = N3.frac (74655485392332043372236266710385933479754210957296903797144337274950175839072) (373259851186783823009596837585278012987427263254994534543882781450634909570985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373259851186783823009596837585278012987427263254994534543882781450634909570985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373259851186783823009596837585278012987427263254994534543882781450634909570985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74655485392332043372236266710385933479754210957296903797144337274950175839072 : Int) * 373259851186783823009596837585278012987427263254994534543882781450634909570985 = (74655485392332043372236266710385933479754210957296903797144337274950175839072 : Int) * 373259851186783823009596837585278012987427263254994534543882781450634909570985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH3)) = q11EdgeS002G014082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 2 3 q11EdgeS002G014082P06LogH3 q11EdgeS002G014082P06LogH2 q11EdgeS002G014082P06LogH3_exact hBridge32
theorem q11EdgeS002G014082P06LogH1_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 1 5 = q11EdgeS002G014082P06LogH1 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH1 = N3.frac (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151) (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P06LogH2 = N3.frac (74655485392332043372236266710385933479754210957296903797144337274950175839072) (373259851186783823009596837585278012987427263254994534543882781450634909570985) := rfl
  have hInt19 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373259851186783823009596837585278012987427263254994534543882781450634909570985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (313649778028797693025 : Int) * (74655485392332043372236266710385933479754210957296903797144337274950175839072 : Int) * (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) = (4683135284387418811389805258233196829349079290589874635132201207915673421889395342399873451374560 : Int) * 4758126819496047693991009 * 373259851186783823009596837585278012987427263254994534543882781450634909570985 := rfl
  have hBridge23 : ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH2) = N3.frac (4683135284387418811389805258233196829349079290589874635132201207915673421889395342399873451374560) (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 + (4683135284387418811389805258233196829349079290589874635132201207915673421889395342399873451374560 : Int) * 3) * (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) = (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151 : Int) * 3 * 355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH2)) = N3.frac (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151) (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151 : Int) * 355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 = (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151 : Int) * 355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH2)) = q11EdgeS002G014082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 1 4 q11EdgeS002G014082P06LogH2 q11EdgeS002G014082P06LogH1 q11EdgeS002G014082P06LogH2_exact hBridge32
theorem q11EdgeS002G014082P06LogH0_exact : hsum (q11EdgeS002G014082P06LogY ^ 2) 0 6 = q11EdgeS002G014082P06LogH0 := by
  have hBridge1 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt2 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge6 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge8 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P06LogH0 = N3.frac (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732) (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P06LogH1 = N3.frac (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151) (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773) := rfl
  have hInt19 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (313649778028797693025 : Int) * (118405863706813705756007610248624419261342573921287179263119906143324744172898748354494265212560526151 : Int) * (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) = (37137972868950191613117918820015756616202752246767353943272360850522114952618763673442787265712181567538598884328982796775 : Int) * 4758126819496047693991009 * 355203541714587955011588661330098558193539674525989768165454321826350485498430576877455596017327454773 := rfl
  have hBridge23 : ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH1) = N3.frac (37137972868950191613117918820015756616202752246767353943272360850522114952618763673442787265712181567538598884328982796775) (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 + (37137972868950191613117918820015756616202752246767353943272360850522114952618763673442787265712181567538598884328982796775 : Int) * 1) * (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) = (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732 : Int) * 1 * 1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH1)) = N3.frac (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732) (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732 : Int) * 1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 = (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732 : Int) * 1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P06LogY ^ 2) * q11EdgeS002G014082P06LogH1)) = q11EdgeS002G014082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 0 5 q11EdgeS002G014082P06LogH1 q11EdgeS002G014082P06LogH0 q11EdgeS002G014082P06LogH1_exact hBridge32
theorem q11EdgeS002G014082P06LogP0_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P06LogP0 := by
  have hBridge1 : q11EdgeS002G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P06LogP1_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P06LogP1 := by
  have hBridge1 : q11EdgeS002G014082P06LogP1 = N3.frac (313649778028797693025) (4758126819496047693991009) := rfl
  have hBridge2 : q11EdgeS002G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt4 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge8 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge10 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (313649778028797693025 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 1 * 4758126819496047693991009 := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogP0 * (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313649778028797693025 : Int) * 4758126819496047693991009 = (313649778028797693025 : Int) * 4758126819496047693991009 := rfl
  have hBridge19 : (q11EdgeS002G014082P06LogP0 * (q11EdgeS002G014082P06LogY ^ 2)) = q11EdgeS002G014082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 0 q11EdgeS002G014082P06LogP0 q11EdgeS002G014082P06LogP1 q11EdgeS002G014082P06LogP0_exact hBridge19
theorem q11EdgeS002G014082P06LogP2_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P06LogP2 := by
  have hBridge1 : q11EdgeS002G014082P06LogP2 = N3.frac (98376183257514064049236104023562133650625) (22639770830407574433809513450254539706366572838081) := rfl
  have hBridge2 : q11EdgeS002G014082P06LogP1 = N3.frac (313649778028797693025) (4758126819496047693991009) := rfl
  have hBridge3 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt4 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge8 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge10 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge9.trans hBridge8
  have hInt11 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22639770830407574433809513450254539706366572838081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313649778028797693025 : Int) * (313649778028797693025 : Int) * (22639770830407574433809513450254539706366572838081 : Int) = (98376183257514064049236104023562133650625 : Int) * 4758126819496047693991009 * 4758126819496047693991009 := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogP1 * (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (98376183257514064049236104023562133650625) (22639770830407574433809513450254539706366572838081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22639770830407574433809513450254539706366572838081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22639770830407574433809513450254539706366572838081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98376183257514064049236104023562133650625 : Int) * 22639770830407574433809513450254539706366572838081 = (98376183257514064049236104023562133650625 : Int) * 22639770830407574433809513450254539706366572838081 := rfl
  have hBridge19 : (q11EdgeS002G014082P06LogP1 * (q11EdgeS002G014082P06LogY ^ 2)) = q11EdgeS002G014082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 1 q11EdgeS002G014082P06LogP1 q11EdgeS002G014082P06LogP2 q11EdgeS002G014082P06LogP1_exact hBridge19
theorem q11EdgeS002G014082P06LogP3_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P06LogP3 := by
  have hBridge1 : q11EdgeS002G014082P06LogP3 = N3.frac (30855668042039610147341719637685259798142370503134721349390625) (107722900775406586727156374483485718033889542064933487602852173578826813729) := rfl
  have hBridge2 : q11EdgeS002G014082P06LogP2 = N3.frac (98376183257514064049236104023562133650625) (22639770830407574433809513450254539706366572838081) := rfl
  have hBridge3 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt4 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge8 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge10 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge9.trans hBridge8
  have hInt11 : (22639770830407574433809513450254539706366572838081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107722900775406586727156374483485718033889542064933487602852173578826813729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98376183257514064049236104023562133650625 : Int) * (313649778028797693025 : Int) * (107722900775406586727156374483485718033889542064933487602852173578826813729 : Int) = (30855668042039610147341719637685259798142370503134721349390625 : Int) * 22639770830407574433809513450254539706366572838081 * 4758126819496047693991009 := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogP2 * (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (30855668042039610147341719637685259798142370503134721349390625) (107722900775406586727156374483485718033889542064933487602852173578826813729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107722900775406586727156374483485718033889542064933487602852173578826813729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107722900775406586727156374483485718033889542064933487602852173578826813729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30855668042039610147341719637685259798142370503134721349390625 : Int) * 107722900775406586727156374483485718033889542064933487602852173578826813729 = (30855668042039610147341719637685259798142370503134721349390625 : Int) * 107722900775406586727156374483485718033889542064933487602852173578826813729 := rfl
  have hBridge19 : (q11EdgeS002G014082P06LogP2 * (q11EdgeS002G014082P06LogY ^ 2)) = q11EdgeS002G014082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 2 q11EdgeS002G014082P06LogP2 q11EdgeS002G014082P06LogP3 q11EdgeS002G014082P06LogP2_exact hBridge19
theorem q11EdgeS002G014082P06LogP4_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P06LogP4 := by
  have hBridge1 : q11EdgeS002G014082P06LogP4 = N3.frac (9677873432315990446276237142412044031461353653936231106323318472169914989562890625) (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561) := rfl
  have hBridge2 : q11EdgeS002G014082P06LogP3 = N3.frac (30855668042039610147341719637685259798142370503134721349390625) (107722900775406586727156374483485718033889542064933487602852173578826813729) := rfl
  have hBridge3 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt4 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge8 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge10 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge9.trans hBridge8
  have hInt11 : (107722900775406586727156374483485718033889542064933487602852173578826813729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30855668042039610147341719637685259798142370503134721349390625 : Int) * (313649778028797693025 : Int) * (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 : Int) = (9677873432315990446276237142412044031461353653936231106323318472169914989562890625 : Int) * 107722900775406586727156374483485718033889542064933487602852173578826813729 * 4758126819496047693991009 := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogP3 * (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (9677873432315990446276237142412044031461353653936231106323318472169914989562890625) (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9677873432315990446276237142412044031461353653936231106323318472169914989562890625 : Int) * 512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 = (9677873432315990446276237142412044031461353653936231106323318472169914989562890625 : Int) * 512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 := rfl
  have hBridge19 : (q11EdgeS002G014082P06LogP3 * (q11EdgeS002G014082P06LogY ^ 2)) = q11EdgeS002G014082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 3 q11EdgeS002G014082P06LogP3 q11EdgeS002G014082P06LogP4 q11EdgeS002G014082P06LogP3_exact hBridge19
theorem q11EdgeS002G014082P06LogP5_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P06LogP5 := by
  have hBridge1 : q11EdgeS002G014082P06LogP5 = N3.frac (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625) (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049) := rfl
  have hBridge2 : q11EdgeS002G014082P06LogP4 = N3.frac (9677873432315990446276237142412044031461353653936231106323318472169914989562890625) (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561) := rfl
  have hBridge3 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt4 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge8 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge10 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge9.trans hBridge8
  have hInt11 : (512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9677873432315990446276237142412044031461353653936231106323318472169914989562890625 : Int) * (313649778028797693025 : Int) * (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 : Int) = (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625 : Int) * 512559223253373672455394893694225913699191449532452767915518501913925664499899822333990759043762561 * 4758126819496047693991009 := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogP4 * (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625) (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625 : Int) * 2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 = (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625 : Int) * 2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 := rfl
  have hBridge19 : (q11EdgeS002G014082P06LogP4 * (q11EdgeS002G014082P06LogY ^ 2)) = q11EdgeS002G014082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 4 q11EdgeS002G014082P06LogP4 q11EdgeS002G014082P06LogP5 q11EdgeS002G014082P06LogP4_exact hBridge19
theorem q11EdgeS002G014082P06LogP6_exact : (q11EdgeS002G014082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P06LogP6 := by
  have hBridge1 : q11EdgeS002G014082P06LogP6 = N3.frac (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625) (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441) := rfl
  have hBridge2 : q11EdgeS002G014082P06LogP5 = N3.frac (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625) (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049) := rfl
  have hBridge3 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hInt4 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge8 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge10 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge9.trans hBridge8
  have hInt11 : (2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3035462853836708857563301714063587826573363841217395217332020901344748076516134179079309453150400390625 : Int) * (313649778028797693025 : Int) * (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 : Int) = (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625 : Int) * 2438821786741939523867194792887689177604251784752170668884632453613016390681778552972581470354560650700586611553021864814049 * 4758126819496047693991009 := rfl
  have hBridge15 : (q11EdgeS002G014082P06LogP5 * (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625) (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625 : Int) * 11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 = (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625 : Int) * 11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 := rfl
  have hBridge19 : (q11EdgeS002G014082P06LogP5 * (q11EdgeS002G014082P06LogY ^ 2)) = q11EdgeS002G014082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06LogY ^ 2) 5 q11EdgeS002G014082P06LogP5 q11EdgeS002G014082P06LogP6 q11EdgeS002G014082P06LogP5_exact hBridge19
def q11EdgeS002G014082P06LogPositive : QI := ⟨((372134521363 : Rat) / 549755813888), ((93033630341 : Rat) / 137438953472)⟩
theorem q11EdgeS002G014082P06LogPositive_exact : logPos q11EdgeS002G014082P06LogArgument q11EdgeS002G014082P06LogK = q11EdgeS002G014082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P06LogArgument q11EdgeS002G014082P06LogK q11EdgeS002G014082P06LogDown q11EdgeS002G014082P06LogUp q11EdgeS002G014082P06LogY q11EdgeS002G014082P06LogH0 q11EdgeS002G014082P06LogP6 q11EdgeS002G014082P06LogPositive
    q11EdgeS002G014082P06LogDown_exact q11EdgeS002G014082P06LogUp_exact q11EdgeS002G014082P06LogY_exact q11EdgeS002G014082P06LogH0_exact q11EdgeS002G014082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06LogDown = N3.frac (1081801467471) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P06LogUp = N3.frac (67612591717) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G014082P06LogY = N3.frac (-17710160305) (2181313095247) := rfl
  have hBridge7 : q11EdgeS002G014082P06LogH0 = N3.frac (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732) (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957) := rfl
  have hBridge8 : q11EdgeS002G014082P06LogP6 = N3.frac (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625) (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081801467471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081801467470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181313095247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181313095246 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17710160305 : Int) * 1 < (0 : Int) * 2181313095247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17710160304 rfl
  have hBridge16 : q11EdgeS002G014082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082P06LogY) = N3.frac (17710160305) (2181313095247) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17710160305) (2181313095247))
  have hInt18 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17710160305 : Int) * (1690140636185033040231579109389988615836362689585501040890993562714670880857425155973672401742976243117074060405128481298932732 : Int) * (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) = (-29932661604831618784222780350585829148587044880680177437923856026399892275300555361833366594422470673410034492332078647925293309131603260 : Int) * 2181313095247 * 1690103498212164090039965991471168600079746486833254273537050290353820358742472537209998958955710530935506521806244152316135957 := rfl
  have hBridge22 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0) = N3.frac (-29932661604831618784222780350585829148587044880680177437923856026399892275300555361833366594422470673410034492332078647925293309131603260) (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29932661604831618784222780350585829148587044880680177437923856026399892275300555361833366594422470673410034492332078647925293309131603260 : Int) * (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) = (-59865323209663237568445560701171658297174089761360354875847712052799784550601110723666733188844941346820068984664157295850586618263206520 : Int) * 1 * 3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) = N3.frac (-59865323209663237568445560701171658297174089761360354875847712052799784550601110723666733188844941346820068984664157295850586618263206520) (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25312444356728381912021826051330369180541394956822303190616151735603114897262626660548834065309585644828856528157527320803713310782557487355285986183554482598927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17710160305 : Int) * (952072250320544508878943188719470211955297597070849929195463497756970833085022363489908497922760813891450380855058837890625 : Int) * (25312444356728381912021826051330369180541394956822303190616151735603114897262626660548834065309585644828856528157527320803713310782557487355285986183554482598927 : Int) = (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * 2181313095247 * 11604223351468093003956961565553247491896500454614410857110997288491819450157909246109316774408574483687284988625976193762820275428246525666462885441 := rfl
  have hBridge32 : ((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) = N3.frac (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625) (25312444356728381912021826051330369180541394956822303190616151735603114897262626660548834065309585644828856528157527320803713310782557487355285986183554482598927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2181313095247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17710160305 : Int) * (-17710160305 : Int) * (4758126819496047693991009 : Int) = (313649778028797693025 : Int) * 2181313095247 * 2181313095247 := rfl
  have hBridge37 : (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) = N3.frac (313649778028797693025) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082P06LogY ^ 2) = (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogY) := pow_two q11EdgeS002G014082P06LogY
  have hBridge39 : (q11EdgeS002G014082P06LogY ^ 2) = N3.frac (313649778028797693025) (4758126819496047693991009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4758126819496047693991009 - (313649778028797693025 : Int) * 1) * (4758126819496047693991009 : Int) = (4757813169718018896297984 : Int) * 1 * 4758126819496047693991009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2)) = N3.frac (4757813169718018896297984) (4758126819496047693991009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25312444356728381912021826051330369180541394956822303190616151735603114897262626660548834065309585644828856528157527320803713310782557487355285986183554482598927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4758126819496047693991009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25310775792006373298801490782827074562997197272780657913793655499961004198541486693937294452938982832997009899858828996127114489535444862678351303551613877092352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4757813169718018896297984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * 4758126819496047693991009 * (25310775792006373298801490782827074562997197272780657913793655499961004198541486693937294452938982832997009899858828996127114489535444862678351303551613877092352 : Int) = (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * 25312444356728381912021826051330369180541394956822303190616151735603114897262626660548834065309585644828856528157527320803713310782557487355285986183554482598927 * (4757813169718018896297984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))) = N3.frac (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625) (25310775792006373298801490782827074562997197272780657913793655499961004198541486693937294452938982832997009899858828996127114489535444862678351303551613877092352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25310775792006373298801490782827074562997197272780657913793655499961004198541486693937294452938982832997009899858828996127114489535444862678351303551613877092352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * (12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 : Int) = (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * 1 * 25310775792006373298801490782827074562997197272780657913793655499961004198541486693937294452938982832997009899858828996127114489535444862678351303551613877092352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2)))) = N3.frac (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625) (12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G014082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G014082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G014082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67612591717 : Int) * 1099511627776 - (1081801467471 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G014082P06LogUp - q11EdgeS002G014082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081801467471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081801467471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081801467471 : Int) = (1 : Int) * 1099511627776 * (1081801467471 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082P06LogUp - q11EdgeS002G014082P06LogDown) / q11EdgeS002G014082P06LogDown) = N3.frac (1) (1081801467471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59865323209663237568445560701171658297174089761360354875847712052799784550601110723666733188844941346820068984664157295850586618263206520 : Int) * 12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 - (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * 3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379) * (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) = (-47471337196060255509308388962574466734175525212722326465954530306033745954966794262629726387803595977360745461371913564878260402092161263611763194372466542593655 : Int) * 3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 * 12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) = N3.frac (-47471337196060255509308388962574466734175525212722326465954530306033745954966794262629726387803595977360745461371913564878260402092161263611763194372466542593655) (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-47471337196060255509308388962574466734175525212722326465954530306033745954966794262629726387803595977360745461371913564878260402092161263611763194372466542593655 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656) * (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 : Int) = (943599410159383900156024647653192053640365992398855501729198890796535968309515370880421115403087675944830386389900981647068148274403571618526375263180928613972067791719817948701 : Int) * 2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogK : Rat) * L2.lo)) = N3.frac (943599410159383900156024647653192053640365992398855501729198890796535968309515370880421115403087675944830386389900981647068148274403571618526375263180928613972067791719817948701) (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59865323209663237568445560701171658297174089761360354875847712052799784550601110723666733188844941346820068984664157295850586618263206520 : Int) * 12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 + (16861352175118930887133579711209685128400647938106050688649558224051961385145143751916258747993853522189857113896394989249976806640625 : Int) * 3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379) * (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) = (-47471337196060255509308381172629761829229455357008499887080000984934398549971376106533826875797436040304332076060371991717933150378174643477278160883181874624905 : Int) * 3686644892972958181951341420790589982200147700229320010578893571585991953519946706703436210797328649021083477614933533100504248426542496379 * 12655387896003186649400745391413537281498598636390328956896827749980502099270743346968647226469491416498504949929414498063557244767722431339175651775806938546176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) = N3.frac (-47471337196060255509308381172629761829229455357008499887080000984934398549971376106533826875797436040304332076060371991717933150378174643477278160883181874624905) (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081801467471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-47471337196060255509308381172629761829229455357008499887080000984934398549971376106533826875797436040304332076060371991717933150378174643477278160883181874624905 : Int) * 1081801467471 + (1 : Int) * 2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656) * (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) = (-47471337193357916224438531469571563836162659250240311044608825962725592675995658510017590384882592307620097216248631669440883532307919841881364009578306624076169 : Int) * 2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 * 1081801467471 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogUp - q11EdgeS002G014082P06LogDown) / q11EdgeS002G014082P06LogDown)) = N3.frac (-47471337193357916224438531469571563836162659250240311044608825962725592675995658510017590384882592307620097216248631669440883532307919841881364009578306624076169) (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-47471337193357916224438531469571563836162659250240311044608825962725592675995658510017590384882592307620097216248631669440883532307919841881364009578306624076169 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656) * (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 : Int) = (943599410160672475942516638742526369423878316802569940421945949964547785892606297509896533488115630705806417576213530481224438096609084700450375482686002066042702431250100638179 : Int) * 2923394603976736116011572185416527112026176285006165989043167210245495984931541713149757509314452517211154643433694749052681723541343881639349575560211402804166656 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogUp - q11EdgeS002G014082P06LogDown) / q11EdgeS002G014082P06LogDown)) + ((q11EdgeS002G014082P06LogK : Rat) * L2.hi)) = N3.frac (943599410160672475942516638742526369423878316802569940421945949964547785892606297509896533488115630705806417576213530481224438096609084700450375482686002066042702431250100638179) (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744269042726 : Int) * 1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 ≤ (943599410159383900156024647653192053640365992398855501729198890796535968309515370880421115403087675944830386389900981647068148274403571618526375263180928613972067791719817948701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982841084435952641539128179674851053233998409727574202840315129182192617206666469515437443090147469292742462035239686335831455227556595478663899246700220142478767294617774718976 rfl
  have hInt115 : (943599410159383900156024647653192053640365992398855501729198890796535968309515370880421115403087675944830386389900981647068148274403571618526375263180928613972067791719817948701 : Int) * 1099511627776 < ((744269042726 : Int)+1) * 1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411142090830664235068562719895865381257243181252081057743165329194451510129617077480563566524059091419668771596702466189441736005765491637267409289930125585521232705382225281023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogK : Rat) * L2.lo))) = N3.frac (744269042726) 1099511627776 := root129_rdn_cert (744269042726 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744269042728 : Int)-1) * 1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 < (943599410160672475942516638742526369423878316802569940421945949964547785892606297509896533488115630705806417576213530481224438096609084700450375482686002066042702431250100638179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005661969687884320352698259488979246428187886484395493114492491194231361661085082166671747180785960762982128141970823812563583101754431632137207086696884653790883248008702459903 rfl
  have hInt119 : (943599410160672475942516638742526369423878316802569940421945949964547785892606297509896533488115630705806417576213530481224438096609084700450375482686002066042702431250100638179 : Int) * 1099511627776 ≤ (744269042728 : Int) * 1393983175266616876607690899570716434491241590979655260583480458376644127336283546996001009614206560712411233631942152525273191233322087115931308536630345728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388321205578732556254992640081737188063053704495259767468987967182412765675198464829329262433420599949429105489971328712709608131567655483794101449933461074209116751991297540096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogUp - q11EdgeS002G014082P06LogDown) / q11EdgeS002G014082P06LogDown)) + ((q11EdgeS002G014082P06LogK : Rat) * L2.hi))) = N3.frac (744269042728) 1099511627776 := root129_rup_cert (744269042728 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082P06LogPositive.lo = N3.frac (372134521363) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G014082P06LogPositive.hi = N3.frac (93033630341) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744269042726 : Int) * 549755813888 = (372134521363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogK : Rat) * L2.lo))) = q11EdgeS002G014082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744269042728 : Int) * 137438953472 = (93033630341 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082P06LogY * q11EdgeS002G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P06LogY) * q11EdgeS002G014082P06LogP6) / ((1 : Rat) - (q11EdgeS002G014082P06LogY ^ 2))))) + ((q11EdgeS002G014082P06LogUp - q11EdgeS002G014082P06LogDown) / q11EdgeS002G014082P06LogDown)) + ((q11EdgeS002G014082P06LogK : Rat) * L2.hi))) = q11EdgeS002G014082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082P06LogValue : QI := ⟨((372134521363 : Rat) / 549755813888), ((93033630341 : Rat) / 137438953472)⟩
theorem q11EdgeS002G014082P06LogValue_exact : logI q11EdgeS002G014082P06LogArgument = q11EdgeS002G014082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P06LogArgument q11EdgeS002G014082P06LogK q11EdgeS002G014082P06LogPositive q11EdgeS002G014082P06LogValue q11EdgeS002G014082P06LogK_exact q11EdgeS002G014082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06LogArgument = N3.frac (12137377892889965044619472548769764533441) (6168039388562555137569341322486025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6168039388562555137569341322486025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6168039388562555137569341322486024999999 rfl
  have hInt7 : (0 : Int) * 6168039388562555137569341322486025000000 < (12137377892889965044619472548769764533441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12137377892889965044619472548769764533440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P06LogPositive.lo = N3.frac (372134521363) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G014082P06LogPositive.hi = N3.frac (93033630341) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G014082P06LogValue.lo = N3.frac (372134521363) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G014082P06LogValue.hi = N3.frac (93033630341) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372134521363 : Int) * 549755813888 = (372134521363 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G014082P06LogPositive.lo = q11EdgeS002G014082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93033630341 : Int) * 137438953472 = (93033630341 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G014082P06LogPositive.hi = q11EdgeS002G014082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P06AtanMagnitude : Rat := ((109401271232807911521 : Rat) / 12989986356250000000)
def q11EdgeS002G014082P06AtanReduced : Rat := ((12989986356250000000 : Rat) / 109401271232807911521)
def q11EdgeS002G014082P06AtanRatio : Rat := ((12989986356250000000 : Rat) / 109401271232807911521)
def q11EdgeS002G014082P06AtanDown : Rat := ((32638197167 : Rat) / 274877906944)
def q11EdgeS002G014082P06AtanUp : Rat := ((130552788669 : Rat) / 1099511627776)
def q11EdgeS002G014082P06AtanIndex : Nat := 0
theorem q11EdgeS002G014082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P06AtanArgument = q11EdgeS002G014082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P06AtanArgument = N3.frac (109401271232807911521) (12989986356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (0 : Int) * 12989986356250000000 ≤ (109401271232807911521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109401271232807911521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P06AtanMagnitude = N3.frac (109401271232807911521) (12989986356250000000) := rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109401271232807911521 : Int) * 12989986356250000000 = (109401271232807911521 : Int) * 12989986356250000000 := rfl
  have hBridge11 : q11EdgeS002G014082P06AtanArgument = q11EdgeS002G014082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P06AtanMagnitude = q11EdgeS002G014082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P06AtanMagnitude = N3.frac (109401271232807911521) (12989986356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt5 : (1 : Int) * 12989986356250000000 < (109401271232807911521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96411284876557911520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12989986356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12989986356250000000 * (109401271232807911521 : Int) = (12989986356250000000 : Int) * 1 * (109401271232807911521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P06AtanMagnitude) = N3.frac (12989986356250000000) (109401271232807911521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P06AtanReduced = N3.frac (12989986356250000000) (109401271232807911521) := rfl
  have hInt14 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12989986356250000000 : Int) * 109401271232807911521 = (12989986356250000000 : Int) * 109401271232807911521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P06AtanMagnitude) = q11EdgeS002G014082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P06AtanIndex_exact : atIdx q11EdgeS002G014082P06AtanReduced = q11EdgeS002G014082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P06AtanReduced = N3.frac (12989986356250000000) (109401271232807911521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109401271232807911521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109401271232807911520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12989986356250000000 : Int) * 8 < (1 : Int) * 109401271232807911521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5481380382807911520 rfl
  have hBridge13 : q11EdgeS002G014082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P06AtanIndex]
theorem q11EdgeS002G014082P06AtanRatio_exact : (q11EdgeS002G014082P06AtanReduced - (q11EdgeS002G014082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P06AtanReduced * ((q11EdgeS002G014082P06AtanIndex : Rat) / 4)) = q11EdgeS002G014082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P06AtanReduced = N3.frac (12989986356250000000) (109401271232807911521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12989986356250000000 : Int) * 1 - (0 : Int) * 109401271232807911521) * (109401271232807911521 : Int) = (12989986356250000000 : Int) * 109401271232807911521 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P06AtanReduced - ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (12989986356250000000) (109401271232807911521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12989986356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109401271232807911521 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P06AtanReduced * ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P06AtanReduced * ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12989986356250000000 : Int) * 1 * (109401271232807911521 : Int) = (12989986356250000000 : Int) * 109401271232807911521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P06AtanReduced - ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P06AtanReduced * ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12989986356250000000) (109401271232807911521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P06AtanRatio = N3.frac (12989986356250000000) (109401271232807911521) := rfl
  have hInt35 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109401271232807911521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12989986356250000000 : Int) * 109401271232807911521 = (12989986356250000000 : Int) * 109401271232807911521 := rfl
  have hBridge38 : ((q11EdgeS002G014082P06AtanReduced - ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P06AtanReduced * ((q11EdgeS002G014082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P06AtanDown_exact : rdn q11EdgeS002G014082P06AtanRatio = q11EdgeS002G014082P06AtanDown := by
  have hBridge1 : q11EdgeS002G014082P06AtanRatio = N3.frac (12989986356250000000) (109401271232807911521) := rfl
  have hInt2 : 0 < (109401271232807911521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130552788668 : Int) * 109401271232807911521 ≤ (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81149430160444555972 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 < ((130552788668 : Int)+1) * 109401271232807911521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28251841072363355548 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P06AtanRatio) = N3.frac (130552788668) 1099511627776 := root129_rdn_cert (130552788668 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130552788668 : Int) * 274877906944 = (32638197167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P06AtanRatio) = q11EdgeS002G014082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P06AtanUp_exact : rup q11EdgeS002G014082P06AtanRatio = q11EdgeS002G014082P06AtanUp := by
  have hBridge1 : q11EdgeS002G014082P06AtanRatio = N3.frac (12989986356250000000) (109401271232807911521) := rfl
  have hInt2 : 0 < (109401271232807911521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130552788669 : Int)-1) * 109401271232807911521 < (12989986356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81149430160444555971 rfl
  have hInt4 : (12989986356250000000 : Int) * 1099511627776 ≤ (130552788669 : Int) * 109401271232807911521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28251841072363355549 rfl
  have hBridge5 : (rup q11EdgeS002G014082P06AtanRatio) = N3.frac (130552788669) 1099511627776 := root129_rup_cert (130552788669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P06AtanUp = N3.frac (130552788669) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130552788669 : Int) * 1099511627776 = (130552788669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P06AtanRatio) = q11EdgeS002G014082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P06AtanH0 : Rat := ((8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G014082P06AtanH1 : Rat := ((37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G014082P06AtanH2 : Rat := ((295954168727880129346912828511367108536171630179563093847040992598966053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G014082P06AtanH3 : Rat := ((559063988053837490170428793472238122891351486719 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G014082P06AtanH4 : Rat := ((821549233756249856177495 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G014082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P06AtanP1 : Rat := ((1065251914311966825889 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G014082P06AtanP2 : Rat := ((1134761640945309912862847303547257640640321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G014082P06AtanP3 : Rat := ((1208807010304780141266622740550684837425746587285457951880070369 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G014082P06AtanP4 : Rat := ((1287683981760892454950614233842491757506978901641712304168283261047736719014890983041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G014082P06AtanP5 : Rat := ((1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G014082P06AtanP6 : Rat := ((1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G014082P06AtanH6_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 6 0 = q11EdgeS002G014082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P06AtanH5_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 5 1 = q11EdgeS002G014082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1065251914311966825889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH6)) = q11EdgeS002G014082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P06AtanDown ^ 2) 5 0 q11EdgeS002G014082P06AtanH6 q11EdgeS002G014082P06AtanH5 q11EdgeS002G014082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58948b143d02bc9d : q11EdgeS002G014082P06AtanH4 = N3.frac (821549233756249856177495) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanH4_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 4 2 = q11EdgeS002G014082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH4 = N3.frac (821549233756249856177495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_58948b143d02bc9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1065251914311966825889 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1065251914311966825889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH5) = N3.frac (-1065251914311966825889) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1065251914311966825889 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821549233756249856177495 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH5)) = N3.frac (821549233756249856177495) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821549233756249856177495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821549233756249856177495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH5)) = q11EdgeS002G014082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P06AtanDown ^ 2) 4 1 q11EdgeS002G014082P06AtanH5 q11EdgeS002G014082P06AtanH4 q11EdgeS002G014082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_48e11cb37a7ced12 : q11EdgeS002G014082P06AtanH3 = N3.frac (559063988053837490170428793472238122891351486719) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanH3_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 3 3 = q11EdgeS002G014082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH3 = N3.frac (559063988053837490170428793472238122891351486719) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48e11cb37a7ced12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P06AtanH4 = N3.frac (821549233756249856177495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_58948b143d02bc9d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1065251914311966825889 : Int) * (821549233756249856177495 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-875156893960374675521778632823135873745168055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH4) = N3.frac (-875156893960374675521778632823135873745168055) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-875156893960374675521778632823135873745168055 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559063988053837490170428793472238122891351486719 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH4)) = N3.frac (559063988053837490170428793472238122891351486719) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559063988053837490170428793472238122891351486719 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559063988053837490170428793472238122891351486719 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH4)) = q11EdgeS002G014082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P06AtanDown ^ 2) 3 2 q11EdgeS002G014082P06AtanH4 q11EdgeS002G014082P06AtanH3 q11EdgeS002G014082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a145af6b8034b583 : q11EdgeS002G014082P06AtanH2 = N3.frac (295954168727880129346912828511367108536171630179563093847040992598966053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanH2_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 2 4 = q11EdgeS002G014082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH2 = N3.frac (295954168727880129346912828511367108536171630179563093847040992598966053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a145af6b8034b583
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P06AtanH3 = N3.frac (559063988053837490170428793472238122891351486719) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48e11cb37a7ced12
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1065251914311966825889 : Int) * (559063988053837490170428793472238122891351486719 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-595543983497232939271006954701311274623405435513354764687167568868191 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH3) = N3.frac (-595543983497232939271006954701311274623405435513354764687167568868191) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-595543983497232939271006954701311274623405435513354764687167568868191 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (295954168727880129346912828511367108536171630179563093847040992598966053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH3)) = N3.frac (295954168727880129346912828511367108536171630179563093847040992598966053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (295954168727880129346912828511367108536171630179563093847040992598966053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (295954168727880129346912828511367108536171630179563093847040992598966053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH3)) = q11EdgeS002G014082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P06AtanDown ^ 2) 2 3 q11EdgeS002G014082P06AtanH3 q11EdgeS002G014082P06AtanH2 q11EdgeS002G014082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84605ee34084763e : q11EdgeS002G014082P06AtanH1 = N3.frac (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanH1_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 1 5 = q11EdgeS002G014082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH1 = N3.frac (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_84605ee34084763e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P06AtanH2 = N3.frac (295954168727880129346912828511367108536171630179563093847040992598966053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a145af6b8034b583
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1065251914311966825889 : Int) * (295954168727880129346912828511367108536171630179563093847040992598966053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-315265744785981135576020769494918736776668745087344970015171098106778426915242822257672546117 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH2) = N3.frac (-315265744785981135576020769494918736776668745087344970015171098106778426915242822257672546117) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-315265744785981135576020769494918736776668745087344970015171098106778426915242822257672546117 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH2)) = N3.frac (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH2)) = q11EdgeS002G014082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P06AtanDown ^ 2) 1 4 q11EdgeS002G014082P06AtanH2 q11EdgeS002G014082P06AtanH1 q11EdgeS002G014082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_997070bc03acfb9d : q11EdgeS002G014082P06AtanH0 = N3.frac (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanH0_exact : hsum (-q11EdgeS002G014082P06AtanDown ^ 2) 0 6 = q11EdgeS002G014082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge8 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (-1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P06AtanH0 = N3.frac (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_997070bc03acfb9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P06AtanH1 = N3.frac (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_84605ee34084763e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1065251914311966825889 : Int) * (37329159097875321738664855552310389679454467169859156941740704405962187992711219508011510962363 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-39764958188667659092348195988308085479535667897358744322698390062455801818862465705223027804001854993785312853015707 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH1) = N3.frac (-39764958188667659092348195988308085479535667897358744322698390062455801818862465705223027804001854993785312853015707) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-39764958188667659092348195988308085479535667897358744322698390062455801818862465705223027804001854993785312853015707 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH1)) = N3.frac (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P06AtanDown ^ 2)) * q11EdgeS002G014082P06AtanH1)) = q11EdgeS002G014082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P06AtanDown ^ 2) 0 5 q11EdgeS002G014082P06AtanH1 q11EdgeS002G014082P06AtanH0 q11EdgeS002G014082P06AtanH1_exact hBridge33
theorem q11EdgeS002G014082P06AtanP0_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82e4c6166cdc75aa : q11EdgeS002G014082P06AtanP1 = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanP1_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP1 = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_82e4c6166cdc75aa
  have hBridge2 : q11EdgeS002G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge10 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1065251914311966825889 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06AtanP0 * (q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1065251914311966825889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1065251914311966825889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P06AtanP0 * (q11EdgeS002G014082P06AtanDown ^ 2)) = q11EdgeS002G014082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06AtanDown ^ 2) 0 q11EdgeS002G014082P06AtanP0 q11EdgeS002G014082P06AtanP1 q11EdgeS002G014082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f958c9c83bf93ec : q11EdgeS002G014082P06AtanP2 = N3.frac (1134761640945309912862847303547257640640321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanP2_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP2 = N3.frac (1134761640945309912862847303547257640640321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f958c9c83bf93ec
  have hBridge2 : q11EdgeS002G014082P06AtanP1 = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_82e4c6166cdc75aa
  have hBridge3 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge10 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1065251914311966825889 : Int) * (1065251914311966825889 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1134761640945309912862847303547257640640321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06AtanP1 * (q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (1134761640945309912862847303547257640640321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1134761640945309912862847303547257640640321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1134761640945309912862847303547257640640321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P06AtanP1 * (q11EdgeS002G014082P06AtanDown ^ 2)) = q11EdgeS002G014082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06AtanDown ^ 2) 1 q11EdgeS002G014082P06AtanP1 q11EdgeS002G014082P06AtanP2 q11EdgeS002G014082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e43ad98d8fb73a3 : q11EdgeS002G014082P06AtanP3 = N3.frac (1208807010304780141266622740550684837425746587285457951880070369) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanP3_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP3 = N3.frac (1208807010304780141266622740550684837425746587285457951880070369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e43ad98d8fb73a3
  have hBridge2 : q11EdgeS002G014082P06AtanP2 = N3.frac (1134761640945309912862847303547257640640321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f958c9c83bf93ec
  have hBridge3 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge10 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1134761640945309912862847303547257640640321 : Int) * (1065251914311966825889 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1208807010304780141266622740550684837425746587285457951880070369 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06AtanP2 * (q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (1208807010304780141266622740550684837425746587285457951880070369) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1208807010304780141266622740550684837425746587285457951880070369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1208807010304780141266622740550684837425746587285457951880070369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P06AtanP2 * (q11EdgeS002G014082P06AtanDown ^ 2)) = q11EdgeS002G014082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06AtanDown ^ 2) 2 q11EdgeS002G014082P06AtanP2 q11EdgeS002G014082P06AtanP3 q11EdgeS002G014082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ec7998b58ed4e5d : q11EdgeS002G014082P06AtanP4 = N3.frac (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanP4_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP4 = N3.frac (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ec7998b58ed4e5d
  have hBridge2 : q11EdgeS002G014082P06AtanP3 = N3.frac (1208807010304780141266622740550684837425746587285457951880070369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e43ad98d8fb73a3
  have hBridge3 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge10 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1208807010304780141266622740550684837425746587285457951880070369 : Int) * (1065251914311966825889 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06AtanP3 * (q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P06AtanP3 * (q11EdgeS002G014082P06AtanDown ^ 2)) = q11EdgeS002G014082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06AtanDown ^ 2) 3 q11EdgeS002G014082P06AtanP3 q11EdgeS002G014082P06AtanP4 q11EdgeS002G014082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d7526c8f25572d0 : q11EdgeS002G014082P06AtanP5 = N3.frac (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanP5_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP5 = N3.frac (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5d7526c8f25572d0
  have hBridge2 : q11EdgeS002G014082P06AtanP4 = N3.frac (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ec7998b58ed4e5d
  have hBridge3 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge10 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1287683981760892454950614233842491757506978901641712304168283261047736719014890983041 : Int) * (1065251914311966825889 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06AtanP4 * (q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P06AtanP4 * (q11EdgeS002G014082P06AtanDown ^ 2)) = q11EdgeS002G014082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06AtanDown ^ 2) 4 q11EdgeS002G014082P06AtanP4 q11EdgeS002G014082P06AtanP5 q11EdgeS002G014082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c8b4b1b1795eb968 : q11EdgeS002G014082P06AtanP6 = N3.frac (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanP6_exact : (q11EdgeS002G014082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P06AtanP6 = N3.frac (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c8b4b1b1795eb968
  have hBridge2 : q11EdgeS002G014082P06AtanP5 = N3.frac (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5d7526c8f25572d0
  have hBridge3 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32638197167 : Int) * (32638197167 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1065251914311966825889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P06AtanDown ^ 2) = (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanDown) := pow_two q11EdgeS002G014082P06AtanDown
  have hBridge10 : (q11EdgeS002G014082P06AtanDown ^ 2) = N3.frac (1065251914311966825889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1371707826599646462522355176199189965996278900895549069963470440579559018354005230924197401378667698748449 : Int) * (1065251914311966825889 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P06AtanP5 * (q11EdgeS002G014082P06AtanDown ^ 2)) = N3.frac (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P06AtanP5 * (q11EdgeS002G014082P06AtanDown ^ 2)) = q11EdgeS002G014082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P06AtanDown ^ 2) 5 q11EdgeS002G014082P06AtanP5 q11EdgeS002G014082P06AtanP6 q11EdgeS002G014082P06AtanP5_exact hBridge19
def q11EdgeS002G014082P06AtanSeries : QI := ⟨((272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Rat) / (45045 * 2 ^ 494)), ((272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G014082P06AtanShifted : QI := ⟨((272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Rat) / (45045 * 2 ^ 494)), ((272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G014082P06AtanPositive : QI := ⟨((63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813 : Rat) / (859165191650390625 * 2 ^ 494)), ((63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G014082P06AtanValue : QI := ⟨((1597164431747 : Rat) / 1099511627776), ((1597164431749 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_61599442209e3943 : q11EdgeS002G014082P06AtanSeries.lo = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6944eaa44b5aa31f : q11EdgeS002G014082P06AtanSeries.hi = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanSeries_exact : atser q11EdgeS002G014082P06AtanRatio = q11EdgeS002G014082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P06AtanRatio q11EdgeS002G014082P06AtanDown q11EdgeS002G014082P06AtanUp q11EdgeS002G014082P06AtanH0 q11EdgeS002G014082P06AtanP6 q11EdgeS002G014082P06AtanSeries
    q11EdgeS002G014082P06AtanDown_exact q11EdgeS002G014082P06AtanUp_exact q11EdgeS002G014082P06AtanH0_exact q11EdgeS002G014082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06AtanDown = N3.frac (32638197167) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G014082P06AtanUp = N3.frac (130552788669) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P06AtanH0 = N3.frac (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_997070bc03acfb9d
  have hBridge7 : q11EdgeS002G014082P06AtanP6 = N3.frac (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c8b4b1b1795eb968
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (32638197167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32638197167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32638197167 : Int) * (8493232008718011745316831425699043279183045367862814549704853900294508319321002207329179008019512688468400061297804133 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (277203780885613930247872532955667085349242461399812586680823343254741121893320665606851956935978329309489888449672617197001491211 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanH0) = N3.frac (277203780885613930247872532955667085349242461399812586680823343254741121893320665606851956935978329309489888449672617197001491211) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32638197167 : Int) * (1461214388161980842636658630116660697550681628961596931157072839794148376104046610339256975973976334134725776315631692391796161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) = N3.frac (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) / (13 : Rat)) = N3.frac (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((277203780885613930247872532955667085349242461399812586680823343254741121893320665606851956935978329309489888449672617197001491211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanH0) - ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) / (13 : Rat))) = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((277203780885613930247872532955667085349242461399812586680823343254741121893320665606851956935978329309489888449672617197001491211 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (47691403304088001475252064511819696058298900981293338110286668791782018392136744574810689942118821454481052228866726000437336915991675887 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (272284031506189854536221867216808170462436575144435277536171523426807346779029910656919882928029122683400368518032272387040925896644466232191029408726503 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanH0) + ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) / (13 : Rat))) = N3.frac (272284031506189854536221867216808170462436575144435277536171523426807346779029910656919882928029122683400368518032272387040925896644466232191029408726503) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((130552788669 : Int) * 274877906944 - (32638197167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G014082P06AtanUp - q11EdgeS002G014082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((272284031506189854536221867216808170462436575144435277536171523426807346779029910656919882928029122683400368518032272387040925896644466232191029408726503 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanH0) + ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P06AtanUp - q11EdgeS002G014082P06AtanDown)) = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P06AtanSeries.lo = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61599442209e3943
  have hBridge52 : q11EdgeS002G014082P06AtanSeries.hi = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6944eaa44b5aa31f
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanH0) - ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) / (13 : Rat))) = q11EdgeS002G014082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanH0) + ((q11EdgeS002G014082P06AtanDown * q11EdgeS002G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P06AtanUp - q11EdgeS002G014082P06AtanDown)) = q11EdgeS002G014082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_35125cf5f9113ce6 : q11EdgeS002G014082P06AtanShifted.lo = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7acbe4f992c14862 : q11EdgeS002G014082P06AtanShifted.hi = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanShifted_exact : atanS q11EdgeS002G014082P06AtanReduced = q11EdgeS002G014082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P06AtanReduced q11EdgeS002G014082P06AtanRatio q11EdgeS002G014082P06AtanIndex q11EdgeS002G014082P06AtanSeries q11EdgeS002G014082P06AtanShifted
    q11EdgeS002G014082P06AtanIndex_exact q11EdgeS002G014082P06AtanRatio_exact q11EdgeS002G014082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06AtanSeries.lo = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61599442209e3943
  have hBridge5 : q11EdgeS002G014082P06AtanSeries.hi = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6944eaa44b5aa31f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P06AtanSeries.lo) = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P06AtanSeries.hi) = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P06AtanShifted.lo = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35125cf5f9113ce6
  have hBridge17 : q11EdgeS002G014082P06AtanShifted.hi = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7acbe4f992c14862
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P06AtanSeries.lo) = q11EdgeS002G014082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P06AtanSeries.hi) = q11EdgeS002G014082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0d78621116544d54 : q11EdgeS002G014082P06AtanPositive.lo = N3.frac (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bb4b86c9a9dc79d : q11EdgeS002G014082P06AtanPositive.hi = N3.frac (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P06AtanPositive_exact : atanP q11EdgeS002G014082P06AtanMagnitude = q11EdgeS002G014082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P06AtanMagnitude q11EdgeS002G014082P06AtanReduced q11EdgeS002G014082P06AtanShifted q11EdgeS002G014082P06AtanPositive
    q11EdgeS002G014082P06AtanReduced_exact q11EdgeS002G014082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06AtanMagnitude = N3.frac (109401271232807911521) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (1 : Int) * 12989986356250000000 < (109401271232807911521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96411284876557911520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P06AtanShifted.lo = N3.frac (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35125cf5f9113ce6
  have hBridge24 : q11EdgeS002G014082P06AtanShifted.hi = N3.frac (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7acbe4f992c14862
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (272284031508285243357719186409435005081720745656432703142069778916431649244443792047836235533227732339682063225916083445329198535685494464534130028215783 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P06AtanShifted.hi) = N3.frac (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (272284031505859353111324537366584673655369664650751266152371160593703060164302861269462375288125684602101485085352718695094879485461435487363207094829593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P06AtanShifted.lo) = N3.frac (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P06AtanPositive.lo = N3.frac (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d78621116544d54
  have hBridge46 : q11EdgeS002G014082P06AtanPositive.hi = N3.frac (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0bb4b86c9a9dc79d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P06AtanShifted.hi) = q11EdgeS002G014082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P06AtanShifted.lo) = q11EdgeS002G014082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P06AtanValue_exact : atanI q11EdgeS002G014082P06AtanArgument = q11EdgeS002G014082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P06AtanArgument q11EdgeS002G014082P06AtanMagnitude q11EdgeS002G014082P06AtanPositive q11EdgeS002G014082P06AtanValue
    q11EdgeS002G014082P06AtanMagnitude_exact q11EdgeS002G014082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06AtanArgument = N3.frac (109401271232807911521) (12989986356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12989986356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989986356249999999 rfl
  have hInt7 : (0 : Int) * 12989986356250000000 ≤ (109401271232807911521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109401271232807911521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P06AtanPositive.lo = N3.frac (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d78621116544d54
  have hBridge10 : q11EdgeS002G014082P06AtanPositive.hi = N3.frac (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0bb4b86c9a9dc79d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1597164431747 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8086114267918809425441615655853207040272282544481929677279869446999294719306268310445736690491138235061732808530857055652847134939960527198974586011384978296052645888 rfl
  have hInt13 : (63832864692233417548190253480806989742536604528816811018522190277598662969530407737202805400750726057626937691426247836232549979780152233940617262715202370117559789813 : Int) * 1099511627776 < ((1597164431747 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35857374309888649969115899099157160535491968498125453288485982192477227147923838676529009688413547965217768476582818359448857260208020976432850719588615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P06AtanPositive.lo) = N3.frac (1597164431747) 1099511627776 := root129_rdn_cert (1597164431747 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1597164431749 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15017231751763543607706397955317844214449336485002128194416822153303035582337883224698655909228469225540912610370202309510105724994470200039953886506226466087675887615 rfl
  have hInt17 : (63832864692279687732858111049787990453250524476510042120273131785854466247124376208549713847891709961579995668250339839282789326000338435135139054752171792711402510091 : Int) * 1099511627776 ≤ (1597164431749 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28926256826043915786851116799692523361314914557605254771349029486173486284892223762276090469676216974738588674743473105591598670153511303591871419093773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G014082P06AtanPositive.hi) = N3.frac (1597164431749) 1099511627776 := root129_rup_cert (1597164431749 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P06AtanValue.lo = N3.frac (1597164431747) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082P06AtanValue.hi = N3.frac (1597164431749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1597164431747 : Int) * 1099511627776 = (1597164431747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P06AtanPositive.lo) = q11EdgeS002G014082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1597164431749 : Int) * 1099511627776 = (1597164431749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P06AtanPositive.hi) = q11EdgeS002G014082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P06 : EV := ⟨⟨((-374530068519 : Rat) / 549755813888), ((-749060137035 : Rat) / 1099511627776)⟩, ⟨((372134521363 : Rat) / 1099511627776), ((93033630341 : Rat) / 274877906944)⟩, ⟨((1597164431747 : Rat) / 1099511627776), ((1597164431749 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082P06AtU_exact : edge q11EdgeS002G014082P06U q11EdgeS002G014082Y = q11EdgeS002G014082P06 := by
  refine q11Edge082_exact q11EdgeS002G014082P06U q11EdgeS002G014082Y q11EdgeS002G014082P06LogArgument q11EdgeS002G014082P06AtanArgument q11EdgeS002G014082P06LogValue q11EdgeS002G014082P06AtanValue q11EdgeS002G014082P06
    q11EdgeS002G014082P06LogArgument_exact q11EdgeS002G014082P06AtanArgument_exact q11EdgeS002G014082P06LogValue_exact q11EdgeS002G014082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P06U = N3.frac (109401271232807911521) (78536866429483645000) := rfl
  have hBridge5 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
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
  have hInt17 : 0 < (78536866429483645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78536866429483644999 rfl
  have hInt18 : (0 : Int) * 78536866429483645000 ≤ (109401271232807911521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109401271232807911521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P06LogValue.lo = N3.frac (372134521363) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G014082P06LogValue.hi = N3.frac (93033630341) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (372134521363 : Int) * (1099511627776 : Int) = (372134521363 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) = N3.frac (372134521363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93033630341 : Int) * (274877906944 : Int) = (93033630341 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) = N3.frac (93033630341) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P06AtanValue.lo = N3.frac (1597164431747) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082P06AtanValue.hi = N3.frac (1597164431749) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((372134521363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727377106413 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) - (1 : Rat)) = N3.frac (-727377106413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109401271232807911521 : Int) * (-727377106413 : Int) * (86352197848307851633119723520000 : Int) = (-79575980107223595955198705684173 : Int) * 78536866429483645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) - (1 : Rat))) = N3.frac (-79575980107223595955198705684173) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1597164431747 : Int) * (1079402473103848145413996544 : Int) = (259339302213516429398359375 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.lo) = N3.frac (259339302213516429398359375) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86352197848307851633119723520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79575980107223595955198705684173 : Int) * 1079402473103848145413996544 + (259339302213516429398359375 : Int) * 86352197848307851633119723520000) * (86352197848307851633119723520000 : Int) = (-58828835930142281603329955684173 : Int) * 86352197848307851633119723520000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.lo)) = N3.frac (-58828835930142281603329955684173) (86352197848307851633119723520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93033630341 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181844276603 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181844276603) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21588049462076962908279930880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109401271232807911521 : Int) * (-181844276603 : Int) * (21588049462076962908279930880000 : Int) = (-19893995026778548670991474443163 : Int) * 78536866429483645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) - (1 : Rat))) = N3.frac (-19893995026778548670991474443163) (21588049462076962908279930880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1597164431749 : Int) * (1079402473103848145413996544 : Int) = (259339302213841179057265625 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.hi) = N3.frac (259339302213841179057265625) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21588049462076962908279930880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21588049462076962908279930880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19893995026778548670991474443163 : Int) * 1079402473103848145413996544 + (259339302213841179057265625 : Int) * 21588049462076962908279930880000) * (21588049462076962908279930880000 : Int) = (-14707208982501725089846161943163 : Int) * 21588049462076962908279930880000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.hi)) = N3.frac (-14707208982501725089846161943163) (21588049462076962908279930880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86352197848307851633119723520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-749060137038 : Int) * 86352197848307851633119723520000 ≤ (-58828835930142281603329955684173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67993011756133483024872743370752 rfl
  have hInt80 : (-58828835930142281603329955684173 : Int) * 1099511627776 < ((-749060137038 : Int)+1) * 86352197848307851633119723520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18359186092174368608246980149247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.lo))) = N3.frac (-749060137038) 1099511627776 := root129_rdn_cert (-749060137038 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21588049462076962908279930880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-749060137035 : Int)-1) * 21588049462076962908279930880000 < (-14707208982501725089846161943163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11035466990040756468154747584511 rfl
  have hInt84 : (-14707208982501725089846161943163 : Int) * 1099511627776 ≤ (-749060137035 : Int) * 21588049462076962908279930880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10552582472036206440125183295488 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.hi))) = N3.frac (-749060137035) 1099511627776 := root129_rup_cert (-749060137035 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P06.g.lo = N3.frac (-374530068519) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-749060137038 : Int) * 549755813888 = (-374530068519 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.lo))) = q11EdgeS002G014082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P06.g.hi = N3.frac (-749060137035) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-749060137035 : Int) * 1099511627776 = (-749060137035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P06AtanValue.hi))) = q11EdgeS002G014082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P06.l.lo = N3.frac (372134521363) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372134521363 : Int) * 1099511627776 = (372134521363 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.lo) = q11EdgeS002G014082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P06.l.hi = N3.frac (93033630341) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93033630341 : Int) * 274877906944 = (93033630341 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P06LogValue.hi) = q11EdgeS002G014082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P06.a.lo = N3.frac (1597164431747) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1597164431747 : Int) * 1099511627776 = (1597164431747 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082P06AtanValue.lo = q11EdgeS002G014082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P06.a.hi = N3.frac (1597164431749) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1597164431749 : Int) * 1099511627776 = (1597164431749 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082P06AtanValue.hi = q11EdgeS002G014082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P06_exact : edge (q11EdgeS002G014082X - pinnedEdge 6) q11EdgeS002G014082Y = q11EdgeS002G014082P06 := by
  rw [q11EdgeS002G014082P06U_exact]
  exact q11EdgeS002G014082P06AtU_exact

end Li2Lean.P0.Q11Data
end
