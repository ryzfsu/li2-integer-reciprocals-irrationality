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
def q11EdgeS002G014082P03U : Rat := ((34713149035966069599 : Rat) / 19634216607370911250)
def q11EdgeS002G014082P03LogArgument : Rat := ((1215548950089164639157101570650112020801 : Rat) / 385502461785159696098083832655376562500)
def q11EdgeS002G014082P03AtanArgument : Rat := ((34713149035966069599 : Rat) / 3247496589062500000)
theorem q11EdgeS002G014082P03U_exact : q11EdgeS002G014082X - pinnedEdge 3 = q11EdgeS002G014082P03U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (20 : Int) * 78536866429483645000) * (19634216607370911250 : Int) = (34713149035966069599 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 3) = N3.frac (34713149035966069599) (19634216607370911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P03U = N3.frac (34713149035966069599) (19634216607370911250) := rfl
  have hInt9 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34713149035966069599 : Int) * 19634216607370911250 = (34713149035966069599 : Int) * 19634216607370911250 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 3) = q11EdgeS002G014082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P03LogArgument_exact : q11EdgeS002G014082P03U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P03LogArgument := by
  have hBridge1 : q11EdgeS002G014082P03U = N3.frac (34713149035966069599) (19634216607370911250) := rfl
  have hInt2 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34713149035966069599 : Int) * (34713149035966069599 : Int) * (385502461785159696098083832655376562500 : Int) = (1205002715993192067162472664400112020801 : Int) * 19634216607370911250 * 19634216607370911250 := rfl
  have hBridge6 : (q11EdgeS002G014082P03U * q11EdgeS002G014082P03U) = N3.frac (1205002715993192067162472664400112020801) (385502461785159696098083832655376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03U ^ 2) = (q11EdgeS002G014082P03U * q11EdgeS002G014082P03U) := pow_two q11EdgeS002G014082P03U
  have hBridge8 : (q11EdgeS002G014082P03U ^ 2) = N3.frac (1205002715993192067162472664400112020801) (385502461785159696098083832655376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt10 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2597997271250000 : Int) * (2597997271250000 : Int) * (246721575542502205502773652899441 : Int) = (6749589821422446076562500000000 : Int) * 15707373285896729 * 15707373285896729 := rfl
  have hBridge14 : (q11EdgeS002G014082Y * q11EdgeS002G014082Y) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G014082Y ^ 2) = (q11EdgeS002G014082Y * q11EdgeS002G014082Y) := pow_two q11EdgeS002G014082Y
  have hBridge16 : (q11EdgeS002G014082Y ^ 2) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := hBridge15.trans hBridge14
  have hInt17 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1205002715993192067162472664400112020801 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 385502461785159696098083832655376562500) * (385502461785159696098083832655376562500 : Int) = (1215548950089164639157101570650112020801 : Int) * 385502461785159696098083832655376562500 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P03U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (1215548950089164639157101570650112020801) (385502461785159696098083832655376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P03LogArgument = N3.frac (1215548950089164639157101570650112020801) (385502461785159696098083832655376562500) := rfl
  have hInt23 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1215548950089164639157101570650112020801 : Int) * 385502461785159696098083832655376562500 = (1215548950089164639157101570650112020801 : Int) * 385502461785159696098083832655376562500 := rfl
  have hBridge26 : ((q11EdgeS002G014082P03U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P03AtanArgument_exact : q11EdgeS002G014082P03U / q11EdgeS002G014082Y = q11EdgeS002G014082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P03U = N3.frac (34713149035966069599) (19634216607370911250) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3247496589062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34713149035966069599 : Int) * 15707373285896729 * (3247496589062500000 : Int) = (34713149035966069599 : Int) * 19634216607370911250 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P03U / q11EdgeS002G014082Y) = N3.frac (34713149035966069599) (3247496589062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P03AtanArgument = N3.frac (34713149035966069599) (3247496589062500000) := rfl
  have hInt10 : (3247496589062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3247496589062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34713149035966069599 : Int) * 3247496589062500000 = (34713149035966069599 : Int) * 3247496589062500000 := rfl
  have hBridge13 : (q11EdgeS002G014082P03U / q11EdgeS002G014082Y) = q11EdgeS002G014082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P03LogK : Int := 2
def q11EdgeS002G014082P03LogDown : Rat := ((54170787529 : Rat) / 68719476736)
def q11EdgeS002G014082P03LogUp : Rat := ((866732600465 : Rat) / 1099511627776)
def q11EdgeS002G014082P03LogY : Rat := ((-14548689207 : Rat) / 122890264265)
theorem q11EdgeS002G014082P03LogK_exact : logRed q11EdgeS002G014082P03LogArgument = q11EdgeS002G014082P03LogK := by
  have hBridge1 : q11EdgeS002G014082P03LogArgument = N3.frac (1215548950089164639157101570650112020801) (385502461785159696098083832655376562500) := rfl
  have hInt2 : (385502461785159696098083832655376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-134125892672016744843247154401116380799 : Int) * 1215548950089164639157101570650112020801 + (422919706562346503723017032431710581328 : Int) * 385502461785159696098083832655376562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P03LogArgument.num = (1215548950089164639157101570650112020801 : Int) ∧ q11EdgeS002G014082P03LogArgument.den = (385502461785159696098083832655376562500 : Nat) := N3.canonical hInt2 (-134125892672016744843247154401116380799) (422919706562346503723017032431710581328) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1215548950089164639157101570650112020801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1215548950089164639157101570650112020801 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1215548950089164639157101570650112020801 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 385502461785159696098083832655376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (385502461785159696098083832655376562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 385502461785159696098083832655376562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (771004923570319392196167665310753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1215548950089164639157101570650112020801 : Int) * 1 * (771004923570319392196167665310753125000 : Int) = (1215548950089164639157101570650112020801 : Int) * 385502461785159696098083832655376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P03LogArgument / pow2z (1 : Int)) = N3.frac (1215548950089164639157101570650112020801) (771004923570319392196167665310753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (771004923570319392196167665310753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771004923570319392196167665310753124999 rfl
  have hInt41 : (4 : Int) * 771004923570319392196167665310753125000 < (1215548950089164639157101570650112020801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562627155986216348686634050707323562402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1215548950089164639157101570650112020801 : Int) - (Nat.log2 385502461785159696098083832655376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G014082P03LogDown_exact : rdn (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK) = q11EdgeS002G014082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogArgument = N3.frac (1215548950089164639157101570650112020801) (385502461785159696098083832655376562500) := rfl
  have hInt10 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215548950089164639157101570650112020801 : Int) * 1 * (1542009847140638784392335330621506250000 : Int) = (1215548950089164639157101570650112020801 : Int) * 385502461785159696098083832655376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK) = N3.frac (1215548950089164639157101570650112020801) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1542009847140638784392335330621506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866732600464 : Int) * 1542009847140638784392335330621506250000 ≤ (1215548950089164639157101570650112020801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644204409219799396189613160523381368576 rfl
  have hInt18 : (1215548950089164639157101570650112020801 : Int) * 1099511627776 < ((866732600464 : Int)+1) * 1542009847140638784392335330621506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897805437920839388202722170098124881423 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK)) = N3.frac (866732600464) 1099511627776 := root129_rdn_cert (866732600464 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P03LogDown = N3.frac (54170787529) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866732600464 : Int) * 68719476736 = (54170787529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK)) = q11EdgeS002G014082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P03LogUp_exact : rup (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK) = q11EdgeS002G014082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogArgument = N3.frac (1215548950089164639157101570650112020801) (385502461785159696098083832655376562500) := rfl
  have hInt10 : (385502461785159696098083832655376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1542009847140638784392335330621506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215548950089164639157101570650112020801 : Int) * 1 * (1542009847140638784392335330621506250000 : Int) = (1215548950089164639157101570650112020801 : Int) * 385502461785159696098083832655376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK) = N3.frac (1215548950089164639157101570650112020801) (1542009847140638784392335330621506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1542009847140638784392335330621506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866732600465 : Int)-1) * 1542009847140638784392335330621506250000 < (1215548950089164639157101570650112020801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644204409219799396189613160523381368575 rfl
  have hInt18 : (1215548950089164639157101570650112020801 : Int) * 1099511627776 ≤ (866732600465 : Int) * 1542009847140638784392335330621506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897805437920839388202722170098124881424 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK)) = N3.frac (866732600465) 1099511627776 := root129_rup_cert (866732600465 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P03LogUp = N3.frac (866732600465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866732600465 : Int) * 1099511627776 = (866732600465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P03LogArgument / pow2z q11EdgeS002G014082P03LogK)) = q11EdgeS002G014082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P03LogY_exact : logCoordinate q11EdgeS002G014082P03LogDown = q11EdgeS002G014082P03LogY := by
  have hBridge1 : q11EdgeS002G014082P03LogDown = N3.frac (54170787529) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((54170787529 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-14548689207 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P03LogDown - (1 : Rat)) = N3.frac (-14548689207) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((54170787529 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (122890264265 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P03LogDown + (1 : Rat)) = N3.frac (122890264265) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14548689207 : Int) * 68719476736 * (122890264265 : Int) = (-14548689207 : Int) * 68719476736 * (122890264265 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P03LogDown - (1 : Rat)) / (q11EdgeS002G014082P03LogDown + (1 : Rat))) = N3.frac (-14548689207) (122890264265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P03LogDown = ((q11EdgeS002G014082P03LogDown - (1 : Rat)) / (q11EdgeS002G014082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P03LogDown = N3.frac (-14548689207) (122890264265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt23 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14548689207 : Int) * 122890264265 = (-14548689207 : Int) * 122890264265 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P03LogDown = q11EdgeS002G014082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P03LogH0 : Rat := ((60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668 : Rat) / 60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125)
def q11EdgeS002G014082P03LogH1 : Rat := ((4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221 : Rat) / 12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375)
def q11EdgeS002G014082P03LogH2 : Rat := ((53579570358781217512052872882664071400435993787393439222983644332768 : Rat) / 265213479899807239135155395173497596955712884404945503868641433328125)
def q11EdgeS002G014082P03LogH3 : Rat := ((2536442057609551131552765344826060144847334807 : Rat) / 17561460763952152262168107743039987789757398125)
def q11EdgeS002G014082P03LogH4 : Rat := ((168027166781113800492116 : Rat) / 1495099688061032063032275)
def q11EdgeS002G014082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P03LogP1 : Rat := ((211664357641878288849 : Rat) / 15102017051121535990225)
def q11EdgeS002G014082P03LogP2 : Rat := ((44801800295948959974975447881720277744801 : Rat) / 228070919012365613794391009649869971295550625)
def q11EdgeS002G014082P03LogP3 : Rat := ((9482944280841749229240254482049764989820707383254882586024049 : Rat) / 3444330907789704404352667469785683077346920576687603946345992640625)
def q11EdgeS002G014082P03LogP4 : Rat := ((2007201309758092317599496952084130731818917511290500848151661988463017614482529601 : Rat) / 52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625)
def q11EdgeS002G014082P03LogP5 : Rat := ((424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249 : Rat) / 785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625)
def q11EdgeS002G014082P03LogP6 : Rat := ((89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401 : Rat) / 11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625)
theorem q11EdgeS002G014082P03LogH6_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 6 0 = q11EdgeS002G014082P03LogH6 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P03LogH5_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 5 1 = q11EdgeS002G014082P03LogH5 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211664357641878288849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15102017051121535990225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH6)) = q11EdgeS002G014082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 5 0 q11EdgeS002G014082P03LogH6 q11EdgeS002G014082P03LogH5 q11EdgeS002G014082P03LogH6_exact hBridge32
theorem q11EdgeS002G014082P03LogH4_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 4 2 = q11EdgeS002G014082P03LogH4 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH4 = N3.frac (168027166781113800492116) (1495099688061032063032275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166122187562336895892475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211664357641878288849 : Int) * (1 : Int) * (166122187562336895892475 : Int) = (211664357641878288849 : Int) * 15102017051121535990225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH5) = N3.frac (211664357641878288849) (166122187562336895892475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166122187562336895892475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1495099688061032063032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166122187562336895892475 + (211664357641878288849 : Int) * 9) * (1495099688061032063032275 : Int) = (168027166781113800492116 : Int) * 9 * 166122187562336895892475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH5)) = N3.frac (168027166781113800492116) (1495099688061032063032275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1495099688061032063032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1495099688061032063032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168027166781113800492116 : Int) * 1495099688061032063032275 = (168027166781113800492116 : Int) * 1495099688061032063032275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH5)) = q11EdgeS002G014082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 4 1 q11EdgeS002G014082P03LogH5 q11EdgeS002G014082P03LogH4 q11EdgeS002G014082P03LogH5_exact hBridge32
theorem q11EdgeS002G014082P03LogH3_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 3 3 = q11EdgeS002G014082P03LogH3 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH3 = N3.frac (2536442057609551131552765344826060144847334807) (17561460763952152262168107743039987789757398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P03LogH4 = N3.frac (168027166781113800492116) (1495099688061032063032275) := rfl
  have hInt19 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1495099688061032063032275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2508780109136021751738301106148569684251056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211664357641878288849 : Int) * (168027166781113800492116 : Int) * (2508780109136021751738301106148569684251056875 : Int) = (3951706924789911402066319811070065799468276 : Int) * 15102017051121535990225 * 1495099688061032063032275 := rfl
  have hBridge23 : ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH4) = N3.frac (3951706924789911402066319811070065799468276) (2508780109136021751738301106148569684251056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2508780109136021751738301106148569684251056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17561460763952152262168107743039987789757398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2508780109136021751738301106148569684251056875 + (3951706924789911402066319811070065799468276 : Int) * 7) * (17561460763952152262168107743039987789757398125 : Int) = (2536442057609551131552765344826060144847334807 : Int) * 7 * 2508780109136021751738301106148569684251056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH4)) = N3.frac (2536442057609551131552765344826060144847334807) (17561460763952152262168107743039987789757398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17561460763952152262168107743039987789757398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17561460763952152262168107743039987789757398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2536442057609551131552765344826060144847334807 : Int) * 17561460763952152262168107743039987789757398125 = (2536442057609551131552765344826060144847334807 : Int) * 17561460763952152262168107743039987789757398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH4)) = q11EdgeS002G014082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 3 2 q11EdgeS002G014082P03LogH4 q11EdgeS002G014082P03LogH3 q11EdgeS002G014082P03LogH4_exact hBridge32
theorem q11EdgeS002G014082P03LogH2_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 2 4 = q11EdgeS002G014082P03LogH2 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH2 = N3.frac (53579570358781217512052872882664071400435993787393439222983644332768) (265213479899807239135155395173497596955712884404945503868641433328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P03LogH3 = N3.frac (2536442057609551131552765344826060144847334807) (17561460763952152262168107743039987789757398125) := rfl
  have hInt19 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17561460763952152262168107743039987789757398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265213479899807239135155395173497596955712884404945503868641433328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211664357641878288849 : Int) * (2536442057609551131552765344826060144847334807 : Int) * (265213479899807239135155395173497596955712884404945503868641433328125 : Int) = (536874378819769685021793847964552009293416906404338449255357667143 : Int) * 15102017051121535990225 * 17561460763952152262168107743039987789757398125 := rfl
  have hBridge23 : ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH3) = N3.frac (536874378819769685021793847964552009293416906404338449255357667143) (265213479899807239135155395173497596955712884404945503868641433328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265213479899807239135155395173497596955712884404945503868641433328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (265213479899807239135155395173497596955712884404945503868641433328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 265213479899807239135155395173497596955712884404945503868641433328125 + (536874378819769685021793847964552009293416906404338449255357667143 : Int) * 5) * (265213479899807239135155395173497596955712884404945503868641433328125 : Int) = (53579570358781217512052872882664071400435993787393439222983644332768 : Int) * 5 * 265213479899807239135155395173497596955712884404945503868641433328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH3)) = N3.frac (53579570358781217512052872882664071400435993787393439222983644332768) (265213479899807239135155395173497596955712884404945503868641433328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265213479899807239135155395173497596955712884404945503868641433328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265213479899807239135155395173497596955712884404945503868641433328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53579570358781217512052872882664071400435993787393439222983644332768 : Int) * 265213479899807239135155395173497596955712884404945503868641433328125 = (53579570358781217512052872882664071400435993787393439222983644332768 : Int) * 265213479899807239135155395173497596955712884404945503868641433328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH3)) = q11EdgeS002G014082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 2 3 q11EdgeS002G014082P03LogH3 q11EdgeS002G014082P03LogH2 q11EdgeS002G014082P03LogH3_exact hBridge32
theorem q11EdgeS002G014082P03LogH1_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 1 5 = q11EdgeS002G014082P03LogH1 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH1 = N3.frac (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221) (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P03LogH2 = N3.frac (53579570358781217512052872882664071400435993787393439222983644332768) (265213479899807239135155395173497596955712884404945503868641433328125) := rfl
  have hInt19 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265213479899807239135155395173497596955712884404945503868641433328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4005258495634167679932992478039718296094363888266549499026955402026260332784371989217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211664357641878288849 : Int) * (53579570358781217512052872882664071400435993787393439222983644332768 : Int) * (4005258495634167679932992478039718296094363888266549499026955402026260332784371989217578125 : Int) = (11340885342719248647524899986509198199114302251668041783952308175589854526807140179704032 : Int) * 15102017051121535990225 * 265213479899807239135155395173497596955712884404945503868641433328125 := rfl
  have hBridge23 : ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH2) = N3.frac (11340885342719248647524899986509198199114302251668041783952308175589854526807140179704032) (4005258495634167679932992478039718296094363888266549499026955402026260332784371989217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4005258495634167679932992478039718296094363888266549499026955402026260332784371989217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4005258495634167679932992478039718296094363888266549499026955402026260332784371989217578125 + (11340885342719248647524899986509198199114302251668041783952308175589854526807140179704032 : Int) * 3) * (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 : Int) = (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221 : Int) * 3 * 4005258495634167679932992478039718296094363888266549499026955402026260332784371989217578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH2)) = N3.frac (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221) (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221 : Int) * 12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 = (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221 : Int) * 12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH2)) = q11EdgeS002G014082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 1 4 q11EdgeS002G014082P03LogH2 q11EdgeS002G014082P03LogH1 q11EdgeS002G014082P03LogH2_exact hBridge32
theorem q11EdgeS002G014082P03LogH0_exact : hsum (q11EdgeS002G014082P03LogY ^ 2) 0 6 = q11EdgeS002G014082P03LogH0 := by
  have hBridge1 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt2 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge6 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge8 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P03LogH0 = N3.frac (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668) (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P03LogH1 = N3.frac (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221) (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375) := rfl
  have hInt19 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211664357641878288849 : Int) * (4039281151662325425875567177999245890691706795021553624378812326553029896364793409756690221 : Int) * (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) = (284990616767184155400578194987569725249885385243451867876273889337762415384866023616320253806056439161750548543 : Int) * 15102017051121535990225 * 12015775486902503039798977434119154888283091664799648497080866206078780998353115967652734375 := rfl
  have hBridge23 : ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH1) = N3.frac (284990616767184155400578194987569725249885385243451867876273889337762415384866023616320253806056439161750548543) (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 + (284990616767184155400578194987569725249885385243451867876273889337762415384866023616320253806056439161750548543 : Int) * 1) * (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) = (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668 : Int) * 1 * 60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH1)) = N3.frac (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668) (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668 : Int) * 60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 = (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668 : Int) * 60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P03LogY ^ 2) * q11EdgeS002G014082P03LogH1)) = q11EdgeS002G014082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 0 5 q11EdgeS002G014082P03LogH1 q11EdgeS002G014082P03LogH0 q11EdgeS002G014082P03LogH1_exact hBridge32
theorem q11EdgeS002G014082P03LogP0_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P03LogP0 := by
  have hBridge1 : q11EdgeS002G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P03LogP1_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P03LogP1 := by
  have hBridge1 : q11EdgeS002G014082P03LogP1 = N3.frac (211664357641878288849) (15102017051121535990225) := rfl
  have hBridge2 : q11EdgeS002G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt4 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge8 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge10 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (211664357641878288849 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 1 * 15102017051121535990225 := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogP0 * (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211664357641878288849 : Int) * 15102017051121535990225 = (211664357641878288849 : Int) * 15102017051121535990225 := rfl
  have hBridge19 : (q11EdgeS002G014082P03LogP0 * (q11EdgeS002G014082P03LogY ^ 2)) = q11EdgeS002G014082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 0 q11EdgeS002G014082P03LogP0 q11EdgeS002G014082P03LogP1 q11EdgeS002G014082P03LogP0_exact hBridge19
theorem q11EdgeS002G014082P03LogP2_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P03LogP2 := by
  have hBridge1 : q11EdgeS002G014082P03LogP2 = N3.frac (44801800295948959974975447881720277744801) (228070919012365613794391009649869971295550625) := rfl
  have hBridge2 : q11EdgeS002G014082P03LogP1 = N3.frac (211664357641878288849) (15102017051121535990225) := rfl
  have hBridge3 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt4 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge8 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge10 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge9.trans hBridge8
  have hInt11 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228070919012365613794391009649869971295550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211664357641878288849 : Int) * (211664357641878288849 : Int) * (228070919012365613794391009649869971295550625 : Int) = (44801800295948959974975447881720277744801 : Int) * 15102017051121535990225 * 15102017051121535990225 := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogP1 * (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (44801800295948959974975447881720277744801) (228070919012365613794391009649869971295550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228070919012365613794391009649869971295550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228070919012365613794391009649869971295550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44801800295948959974975447881720277744801 : Int) * 228070919012365613794391009649869971295550625 = (44801800295948959974975447881720277744801 : Int) * 228070919012365613794391009649869971295550625 := rfl
  have hBridge19 : (q11EdgeS002G014082P03LogP1 * (q11EdgeS002G014082P03LogY ^ 2)) = q11EdgeS002G014082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 1 q11EdgeS002G014082P03LogP1 q11EdgeS002G014082P03LogP2 q11EdgeS002G014082P03LogP1_exact hBridge19
theorem q11EdgeS002G014082P03LogP3_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P03LogP3 := by
  have hBridge1 : q11EdgeS002G014082P03LogP3 = N3.frac (9482944280841749229240254482049764989820707383254882586024049) (3444330907789704404352667469785683077346920576687603946345992640625) := rfl
  have hBridge2 : q11EdgeS002G014082P03LogP2 = N3.frac (44801800295948959974975447881720277744801) (228070919012365613794391009649869971295550625) := rfl
  have hBridge3 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt4 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge8 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge10 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge9.trans hBridge8
  have hInt11 : (228070919012365613794391009649869971295550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3444330907789704404352667469785683077346920576687603946345992640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44801800295948959974975447881720277744801 : Int) * (211664357641878288849 : Int) * (3444330907789704404352667469785683077346920576687603946345992640625 : Int) = (9482944280841749229240254482049764989820707383254882586024049 : Int) * 228070919012365613794391009649869971295550625 * 15102017051121535990225 := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogP2 * (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (9482944280841749229240254482049764989820707383254882586024049) (3444330907789704404352667469785683077346920576687603946345992640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3444330907789704404352667469785683077346920576687603946345992640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3444330907789704404352667469785683077346920576687603946345992640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9482944280841749229240254482049764989820707383254882586024049 : Int) * 3444330907789704404352667469785683077346920576687603946345992640625 = (9482944280841749229240254482049764989820707383254882586024049 : Int) * 3444330907789704404352667469785683077346920576687603946345992640625 := rfl
  have hBridge19 : (q11EdgeS002G014082P03LogP2 * (q11EdgeS002G014082P03LogY ^ 2)) = q11EdgeS002G014082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 2 q11EdgeS002G014082P03LogP2 q11EdgeS002G014082P03LogP3 q11EdgeS002G014082P03LogP2_exact hBridge19
theorem q11EdgeS002G014082P03LogP4_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P03LogP4 := by
  have hBridge1 : q11EdgeS002G014082P03LogP4 = N3.frac (2007201309758092317599496952084130731818917511290500848151661988463017614482529601) (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625) := rfl
  have hBridge2 : q11EdgeS002G014082P03LogP3 = N3.frac (9482944280841749229240254482049764989820707383254882586024049) (3444330907789704404352667469785683077346920576687603946345992640625) := rfl
  have hBridge3 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt4 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge8 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge10 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge9.trans hBridge8
  have hInt11 : (3444330907789704404352667469785683077346920576687603946345992640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9482944280841749229240254482049764989820707383254882586024049 : Int) * (211664357641878288849 : Int) * (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 : Int) = (2007201309758092317599496952084130731818917511290500848151661988463017614482529601 : Int) * 3444330907789704404352667469785683077346920576687603946345992640625 * 15102017051121535990225 := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogP3 * (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (2007201309758092317599496952084130731818917511290500848151661988463017614482529601) (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2007201309758092317599496952084130731818917511290500848151661988463017614482529601 : Int) * 52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 = (2007201309758092317599496952084130731818917511290500848151661988463017614482529601 : Int) * 52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 := rfl
  have hBridge19 : (q11EdgeS002G014082P03LogP3 * (q11EdgeS002G014082P03LogY ^ 2)) = q11EdgeS002G014082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 3 q11EdgeS002G014082P03LogP3 q11EdgeS002G014082P03LogP4 q11EdgeS002G014082P03LogP3_exact hBridge19
theorem q11EdgeS002G014082P03LogP5_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P03LogP5 := by
  have hBridge1 : q11EdgeS002G014082P03LogP5 = N3.frac (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249) (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625) := rfl
  have hBridge2 : q11EdgeS002G014082P03LogP4 = N3.frac (2007201309758092317599496952084130731818917511290500848151661988463017614482529601) (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625) := rfl
  have hBridge3 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt4 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge8 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge10 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge9.trans hBridge8
  have hInt11 : (52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2007201309758092317599496952084130731818917511290500848151661988463017614482529601 : Int) * (211664357641878288849 : Int) * (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 : Int) = (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249 : Int) * 52016344099145034804324577636879458390835894652812331156194226000341043282913921937890625 * 15102017051121535990225 := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogP4 * (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249) (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249 : Int) * 785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 = (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249 : Int) * 785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 := rfl
  have hBridge19 : (q11EdgeS002G014082P03LogP4 * (q11EdgeS002G014082P03LogY ^ 2)) = q11EdgeS002G014082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 4 q11EdgeS002G014082P03LogP4 q11EdgeS002G014082P03LogP5 q11EdgeS002G014082P03LogP4_exact hBridge19
theorem q11EdgeS002G014082P03LogP6_exact : (q11EdgeS002G014082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P03LogP6 := by
  have hBridge1 : q11EdgeS002G014082P03LogP6 = N3.frac (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401) (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625) := rfl
  have hBridge2 : q11EdgeS002G014082P03LogP5 = N3.frac (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249) (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625) := rfl
  have hBridge3 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hInt4 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge8 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge10 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge9.trans hBridge8
  have hInt11 : (785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424852975887883378034333208837685092161343393890884991706604495429138023239197041632123617894870719249 : Int) * (211664357641878288849 : Int) * (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 : Int) = (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401 : Int) * 785551715522293408024872147391362543705451738644103475746007074573056651873073955954405710049206763057119140625 * 15102017051121535990225 := rfl
  have hBridge15 : (q11EdgeS002G014082P03LogP5 * (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401) (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401 : Int) * 11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 = (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401 : Int) * 11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 := rfl
  have hBridge19 : (q11EdgeS002G014082P03LogP5 * (q11EdgeS002G014082P03LogY ^ 2)) = q11EdgeS002G014082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03LogY ^ 2) 5 q11EdgeS002G014082P03LogP5 q11EdgeS002G014082P03LogP6 q11EdgeS002G014082P03LogP5_exact hBridge19
def q11EdgeS002G014082P03LogPositive : QI := ⟨((1262682985765 : Rat) / 1099511627776), ((315670746443 : Rat) / 274877906944)⟩
theorem q11EdgeS002G014082P03LogPositive_exact : logPos q11EdgeS002G014082P03LogArgument q11EdgeS002G014082P03LogK = q11EdgeS002G014082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P03LogArgument q11EdgeS002G014082P03LogK q11EdgeS002G014082P03LogDown q11EdgeS002G014082P03LogUp q11EdgeS002G014082P03LogY q11EdgeS002G014082P03LogH0 q11EdgeS002G014082P03LogP6 q11EdgeS002G014082P03LogPositive
    q11EdgeS002G014082P03LogDown_exact q11EdgeS002G014082P03LogUp_exact q11EdgeS002G014082P03LogY_exact q11EdgeS002G014082P03LogH0_exact q11EdgeS002G014082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03LogDown = N3.frac (54170787529) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G014082P03LogUp = N3.frac (866732600465) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P03LogY = N3.frac (-14548689207) (122890264265) := rfl
  have hBridge7 : q11EdgeS002G014082P03LogH0 = N3.frac (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668) (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125) := rfl
  have hBridge8 : q11EdgeS002G014082P03LogP6 = N3.frac (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401) (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (54170787529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54170787528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (122890264265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122890264264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14548689207 : Int) * 1 < (0 : Int) * 122890264265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14548689206 rfl
  have hBridge16 : q11EdgeS002G014082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082P03LogY) = N3.frac (14548689207) (122890264265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14548689207) (122890264265))
  have hInt18 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14548689207 : Int) * (60772472711983776573315733544122485590569669260839419500318818631463124609611560632105559927594977194559924376668 : Int) * (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) = (-884159817827540389791298056816662664397533968156734130244433729682558071626351800630740257403292746177905110893565934222276 : Int) * 122890264265 * 60487482095216592417915155349134915865319783875595967632442544742125362194226694608489239673788920755398173828125 := rfl
  have hBridge22 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0) = N3.frac (-884159817827540389791298056816662664397533968156734130244433729682558071626351800630740257403292746177905110893565934222276) (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-884159817827540389791298056816662664397533968156734130244433729682558071626351800630740257403292746177905110893565934222276 : Int) * (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) = (-1768319635655080779582596113633325328795067936313468260488867459365116143252703601261480514806585492355810221787131868444552 : Int) * 1 * 7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) = N3.frac (-1768319635655080779582596113633325328795067936313468260488867459365116143252703601261480514806585492355810221787131868444552) (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1457898253880932458629086007646402912280130426181712733196066567093566159626358561907938815881154082305880317195126841994423582167014615478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14548689207 : Int) * (89926232233549240477945101737522925662245160866951860626300231873208788531241855305183869433802026392365840738622006354401 : Int) * (1457898253880932458629086007646402912280130426181712733196066567093566159626358561907938815881154082305880317195126841994423582167014615478515625 : Int) = (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * 122890264265 * 11863415402355449224235468834406635103024696276022063229111622800151085342174225829897875155986459317635354726081130719866660400390625 := rfl
  have hBridge32 : ((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) = N3.frac (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007) (1457898253880932458629086007646402912280130426181712733196066567093566159626358561907938815881154082305880317195126841994423582167014615478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (122890264265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14548689207 : Int) * (-14548689207 : Int) * (15102017051121535990225 : Int) = (211664357641878288849 : Int) * 122890264265 * 122890264265 := rfl
  have hBridge37 : (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) = N3.frac (211664357641878288849) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082P03LogY ^ 2) = (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogY) := pow_two q11EdgeS002G014082P03LogY
  have hBridge39 : (q11EdgeS002G014082P03LogY ^ 2) = N3.frac (211664357641878288849) (15102017051121535990225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15102017051121535990225 - (211664357641878288849 : Int) * 1) * (15102017051121535990225 : Int) = (14890352693479657701376 : Int) * 1 * 15102017051121535990225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2)) = N3.frac (14890352693479657701376) (15102017051121535990225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1457898253880932458629086007646402912280130426181712733196066567093566159626358561907938815881154082305880317195126841994423582167014615478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15102017051121535990225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1437464884194595970191046957754941706614071062300289205841067922886743313575886322325249504056812765663667597448716039334118918874726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14890352693479657701376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * 15102017051121535990225 * (1437464884194595970191046957754941706614071062300289205841067922886743313575886322325249504056812765663667597448716039334118918874726400000000000 : Int) = (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * 1457898253880932458629086007646402912280130426181712733196066567093566159626358561907938815881154082305880317195126841994423582167014615478515625 * (14890352693479657701376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))) = N3.frac (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007) (1437464884194595970191046957754941706614071062300289205841067922886743313575886322325249504056812765663667597448716039334118918874726400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1437464884194595970191046957754941706614071062300289205841067922886743313575886322325249504056812765663667597448716039334118918874726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * (718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 : Int) = (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * 1 * 1437464884194595970191046957754941706614071062300289205841067922886743313575886322325249504056812765663667597448716039334118918874726400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2)))) = N3.frac (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007) (718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G014082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G014082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G014082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((866732600465 : Int) * 68719476736 - (54170787529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G014082P03LogUp - q11EdgeS002G014082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866732600464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54170787529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (866732600464 : Int) = (1 : Int) * 1099511627776 * (54170787529 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082P03LogUp - q11EdgeS002G014082P03LogDown) / q11EdgeS002G014082P03LogDown) = N3.frac (1) (866732600464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11068479608298388970471061574713051140928347179712226884976223006227923514534324681904421181237458295610240500355113502872715675335393280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1768319635655080779582596113633325328795067936313468260488867459365116143252703601261480514806585492355810221787131868444552 : Int) * 718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 - (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * 7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125) * (11068479608298388970471061574713051140928347179712226884976223006227923514534324681904421181237458295610240500355113502872715675335393280000000000 : Int) = (-2633090304991107859299226296937116321193953339079084121772943341513694165788174945666749838153390403276464570299736211650977553852519356466020463 : Int) * 7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 * 718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) = N3.frac (-2633090304991107859299226296937116321193953339079084121772943341513694165788174945666749838153390403276464570299736211650977553852519356466020463) (11068479608298388970471061574713051140928347179712226884976223006227923514534324681904421181237458295610240500355113502872715675335393280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11068479608298388970471061574713051140928347179712226884976223006227923514534324681904421181237458295610240500355113502872715675335393280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2633090304991107859299226296937116321193953339079084121772943341513694165788174945666749838153390403276464570299736211650977553852519356466020463 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11068479608298388970471061574713051140928347179712226884976223006227923514534324681904421181237458295610240500355113502872715675335393280000000000) * (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 : Int) = (620658230574386935822256135408514765295942230882247016613803111444070097497202855859805095986955971238272413777263416706619621202976682146746393937595949 : Int) * 11068479608298388970471061574713051140928347179712226884976223006227923514534324681904421181237458295610240500355113502872715675335393280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogK : Rat) * L2.lo)) = N3.frac (620658230574386935822256135408514765295942230882247016613803111444070097497202855859805095986955971238272413777263416706619621202976682146746393937595949) (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1768319635655080779582596113633325328795067936313468260488867459365116143252703601261480514806585492355810221787131868444552 : Int) * 718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 + (1308308804322413338244527423187216735497369499293001297682422443795350094162023762585184252382052742349342054349470891900959245650007 : Int) * 7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125) * (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 : Int) = (-13165451524754059740630479830595924382798935318128825705973594507725377772596390813832797531328833641515486729176882381885069251909849058500001237 : Int) * 7433322659405622934650388761203718149827689389204674346719250710788872037807358757754693375920842865460025007036687939453125 * 718732442097297985095523478877470853307035531150144602920533961443371656787943161162624752028406382831833798724358019667059459437363200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) = N3.frac (-13165451524754059740630479830595924382798935318128825705973594507725377772596390813832797531328833641515486729176882381885069251909849058500001237) (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866732600464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13165451524754059740630479830595924382798935318128825705973594507725377772596390813832797531328833641515486729176882381885069251909849058500001237 : Int) * 866732600464 + (1 : Int) * 55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000) * (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 : Int) = (-13165451524690207985184954035990262452952823472034602598049833924186399079203464894306574568503442452635311021193070911083939762765631458500001237 : Int) * 55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 * 866732600464 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogUp - q11EdgeS002G014082P03LogDown) / q11EdgeS002G014082P03LogDown)) = N3.frac (-13165451524690207985184954035990262452952823472034602598049833924186399079203464894306574568503442452635311021193070911083939762765631458500001237) (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13165451524690207985184954035990262452952823472034602598049833924186399079203464894306574568503442452635311021193070911083939762765631458500001237 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000) * (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 : Int) = (620658230576978061910360258892677880947520881654785576401148485029804414084968208048178668813214299466456554813571861336766597877786413190289638417609171 : Int) * 55342398041491944852355307873565255704641735898561134424881115031139617572671623409522105906187291478051202501775567514363578376676966400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogUp - q11EdgeS002G014082P03LogDown) / q11EdgeS002G014082P03LogDown)) + ((q11EdgeS002G014082P03LogK : Rat) * L2.hi)) = N3.frac (620658230576978061910360258892677880947520881654785576401148485029804414084968208048178668813214299466456554813571861336766597877786413190289638417609171) (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262682985765 : Int) * 540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 ≤ (620658230574386935822256135408514765295942230882247016613803111444070097497202855859805095986955971238272413777263416706619621202976682146746393937595949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535864370831260342061423634521977523635405858632565700934909506393534533905025187593762242365311716783131996323480121938542301957845700584260049173479424 rfl
  have hInt115 : (620658230574386935822256135408514765295942230882247016613803111444070097497202855859805095986955971238272413777263416706619621202976682146746393937595949 : Int) * 1099511627776 < ((1262682985765 : Int)+1) * 540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4588735042684431887358668930808176605236093501820377433070132582438293953096134764852073124798551557211778107921904568914518126890299415739950826520575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogK : Rat) * L2.lo))) = N3.frac (1262682985765) 1099511627776 := root129_rdn_cert (1262682985765 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262682985772 : Int)-1) * 540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 < (620658230576978061910360258892677880947520881654785576401148485029804414084968208048178668813214299466456554813571861336766597877786413190289638417609171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142118998491815700218625660972248497195265937337057347880603996214497917728848093622251655071884978240926823042736568738952576220421573451924468395933695 rfl
  have hInt119 : (620658230576978061910360258892677880947520881654785576401148485029804414084968208048178668813214299466456554813571861336766597877786413190289638417609171 : Int) * 1099511627776 ≤ (1262682985772 : Int) * 540453105873944773948782303452785700240641952134386078367979638975972827858121322358614315490110268340343774431402026507456820084736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398334107382129073730156642480537203045376014797328730487375642761474910129273228736362660418225290099416951388665457768504243864314426548075531604066304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogUp - q11EdgeS002G014082P03LogDown) / q11EdgeS002G014082P03LogDown)) + ((q11EdgeS002G014082P03LogK : Rat) * L2.hi))) = N3.frac (1262682985772) 1099511627776 := root129_rup_cert (1262682985772 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082P03LogPositive.lo = N3.frac (1262682985765) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082P03LogPositive.hi = N3.frac (315670746443) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262682985765 : Int) * 1099511627776 = (1262682985765 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogK : Rat) * L2.lo))) = q11EdgeS002G014082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262682985772 : Int) * 274877906944 = (315670746443 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082P03LogY * q11EdgeS002G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P03LogY) * q11EdgeS002G014082P03LogP6) / ((1 : Rat) - (q11EdgeS002G014082P03LogY ^ 2))))) + ((q11EdgeS002G014082P03LogUp - q11EdgeS002G014082P03LogDown) / q11EdgeS002G014082P03LogDown)) + ((q11EdgeS002G014082P03LogK : Rat) * L2.hi))) = q11EdgeS002G014082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082P03LogValue : QI := ⟨((1262682985765 : Rat) / 1099511627776), ((315670746443 : Rat) / 274877906944)⟩
theorem q11EdgeS002G014082P03LogValue_exact : logI q11EdgeS002G014082P03LogArgument = q11EdgeS002G014082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P03LogArgument q11EdgeS002G014082P03LogK q11EdgeS002G014082P03LogPositive q11EdgeS002G014082P03LogValue q11EdgeS002G014082P03LogK_exact q11EdgeS002G014082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03LogArgument = N3.frac (1215548950089164639157101570650112020801) (385502461785159696098083832655376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (385502461785159696098083832655376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385502461785159696098083832655376562499 rfl
  have hInt7 : (0 : Int) * 385502461785159696098083832655376562500 < (1215548950089164639157101570650112020801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215548950089164639157101570650112020800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P03LogPositive.lo = N3.frac (1262682985765) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P03LogPositive.hi = N3.frac (315670746443) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G014082P03LogValue.lo = N3.frac (1262682985765) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P03LogValue.hi = N3.frac (315670746443) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1262682985765 : Int) * 1099511627776 = (1262682985765 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P03LogPositive.lo = q11EdgeS002G014082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315670746443 : Int) * 274877906944 = (315670746443 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G014082P03LogPositive.hi = q11EdgeS002G014082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P03AtanMagnitude : Rat := ((34713149035966069599 : Rat) / 3247496589062500000)
def q11EdgeS002G014082P03AtanReduced : Rat := ((3247496589062500000 : Rat) / 34713149035966069599)
def q11EdgeS002G014082P03AtanRatio : Rat := ((3247496589062500000 : Rat) / 34713149035966069599)
def q11EdgeS002G014082P03AtanDown : Rat := ((102861894123 : Rat) / 1099511627776)
def q11EdgeS002G014082P03AtanUp : Rat := ((25715473531 : Rat) / 274877906944)
def q11EdgeS002G014082P03AtanIndex : Nat := 0
theorem q11EdgeS002G014082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P03AtanArgument = q11EdgeS002G014082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P03AtanArgument = N3.frac (34713149035966069599) (3247496589062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3247496589062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247496589062499999 rfl
  have hInt5 : (0 : Int) * 3247496589062500000 ≤ (34713149035966069599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34713149035966069599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P03AtanMagnitude = N3.frac (34713149035966069599) (3247496589062500000) := rfl
  have hInt8 : (3247496589062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3247496589062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34713149035966069599 : Int) * 3247496589062500000 = (34713149035966069599 : Int) * 3247496589062500000 := rfl
  have hBridge11 : q11EdgeS002G014082P03AtanArgument = q11EdgeS002G014082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P03AtanMagnitude = q11EdgeS002G014082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P03AtanMagnitude = N3.frac (34713149035966069599) (3247496589062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3247496589062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247496589062499999 rfl
  have hInt5 : (1 : Int) * 3247496589062500000 < (34713149035966069599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31465652446903569598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3247496589062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3247496589062500000 * (34713149035966069599 : Int) = (3247496589062500000 : Int) * 1 * (34713149035966069599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P03AtanMagnitude) = N3.frac (3247496589062500000) (34713149035966069599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P03AtanReduced = N3.frac (3247496589062500000) (34713149035966069599) := rfl
  have hInt14 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3247496589062500000 : Int) * 34713149035966069599 = (3247496589062500000 : Int) * 34713149035966069599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P03AtanMagnitude) = q11EdgeS002G014082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P03AtanIndex_exact : atIdx q11EdgeS002G014082P03AtanReduced = q11EdgeS002G014082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P03AtanReduced = N3.frac (3247496589062500000) (34713149035966069599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34713149035966069599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34713149035966069598 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3247496589062500000 : Int) * 8 < (1 : Int) * 34713149035966069599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8733176323466069598 rfl
  have hBridge13 : q11EdgeS002G014082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G014082P03AtanIndex]
theorem q11EdgeS002G014082P03AtanRatio_exact : (q11EdgeS002G014082P03AtanReduced - (q11EdgeS002G014082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P03AtanReduced * ((q11EdgeS002G014082P03AtanIndex : Rat) / 4)) = q11EdgeS002G014082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P03AtanReduced = N3.frac (3247496589062500000) (34713149035966069599) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G014082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G014082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G014082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3247496589062500000 : Int) * 1 - (0 : Int) * 34713149035966069599) * (34713149035966069599 : Int) = (3247496589062500000 : Int) * 34713149035966069599 * 1 := rfl
  have hBridge16 : (q11EdgeS002G014082P03AtanReduced - ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3247496589062500000) (34713149035966069599) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3247496589062500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34713149035966069599 * 1 := rfl
  have hBridge22 : (q11EdgeS002G014082P03AtanReduced * ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P03AtanReduced * ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3247496589062500000 : Int) * 1 * (34713149035966069599 : Int) = (3247496589062500000 : Int) * 34713149035966069599 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P03AtanReduced - ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P03AtanReduced * ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3247496589062500000) (34713149035966069599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P03AtanRatio = N3.frac (3247496589062500000) (34713149035966069599) := rfl
  have hInt35 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34713149035966069599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3247496589062500000 : Int) * 34713149035966069599 = (3247496589062500000 : Int) * 34713149035966069599 := rfl
  have hBridge38 : ((q11EdgeS002G014082P03AtanReduced - ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P03AtanReduced * ((q11EdgeS002G014082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P03AtanDown_exact : rdn q11EdgeS002G014082P03AtanRatio = q11EdgeS002G014082P03AtanDown := by
  have hBridge1 : q11EdgeS002G014082P03AtanRatio = N3.frac (3247496589062500000) (34713149035966069599) := rfl
  have hInt2 : 0 < (34713149035966069599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102861894123 : Int) * 34713149035966069599 ≤ (3247496589062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23655762687212933323 rfl
  have hInt4 : (3247496589062500000 : Int) * 1099511627776 < ((102861894123 : Int)+1) * 34713149035966069599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11057386348753136275 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P03AtanRatio) = N3.frac (102861894123) 1099511627776 := root129_rdn_cert (102861894123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102861894123 : Int) * 1099511627776 = (102861894123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P03AtanRatio) = q11EdgeS002G014082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P03AtanUp_exact : rup q11EdgeS002G014082P03AtanRatio = q11EdgeS002G014082P03AtanUp := by
  have hBridge1 : q11EdgeS002G014082P03AtanRatio = N3.frac (3247496589062500000) (34713149035966069599) := rfl
  have hInt2 : 0 < (34713149035966069599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102861894124 : Int)-1) * 34713149035966069599 < (3247496589062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23655762687212933322 rfl
  have hInt4 : (3247496589062500000 : Int) * 1099511627776 ≤ (102861894124 : Int) * 34713149035966069599 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11057386348753136276 rfl
  have hBridge5 : (rup q11EdgeS002G014082P03AtanRatio) = N3.frac (102861894124) 1099511627776 := root129_rup_cert (102861894124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P03AtanUp = N3.frac (25715473531) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102861894124 : Int) * 274877906944 = (25715473531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P03AtanRatio) = q11EdgeS002G014082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P03AtanH0 : Rat := ((991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G014082P03AtanH1 : Rat := ((818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G014082P03AtanH2 : Rat := ((135202478401432205532963090566249844757890674967970616823454961234834917157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G014082P03AtanH3 : Rat := ((15967866483170679764813806482716976463016358948311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G014082P03AtanH4 : Rat := ((13202958892397779564315775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P03AtanP1 : Rat := ((10580569262571261939129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082P03AtanP2 : Rat := ((111948445920067777671723965108693425301278641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082P03AtanP3 : Rat := ((1184478285894490323688868418985660825824614821654914489500809843689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082P03AtanP4 : Rat := ((12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082P03AtanP5 : Rat := ((132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082P03AtanP6 : Rat := ((1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082P03AtanH6_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 6 0 = q11EdgeS002G014082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P03AtanH5_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 5 1 = q11EdgeS002G014082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10580569262571261939129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH6)) = q11EdgeS002G014082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P03AtanDown ^ 2) 5 0 q11EdgeS002G014082P03AtanH6 q11EdgeS002G014082P03AtanH5 q11EdgeS002G014082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2c5fe993c21647e : q11EdgeS002G014082P03AtanH4 = N3.frac (13202958892397779564315775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanH4_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 4 2 = q11EdgeS002G014082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH4 = N3.frac (13202958892397779564315775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2c5fe993c21647e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10580569262571261939129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10580569262571261939129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH5) = N3.frac (-10580569262571261939129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10580569262571261939129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13202958892397779564315775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH5)) = N3.frac (13202958892397779564315775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13202958892397779564315775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13202958892397779564315775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH5)) = q11EdgeS002G014082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P03AtanDown ^ 2) 4 1 q11EdgeS002G014082P03AtanH5 q11EdgeS002G014082P03AtanH4 q11EdgeS002G014082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7da1913d8eb0c47d : q11EdgeS002G014082P03AtanH3 = N3.frac (15967866483170679764813806482716976463016358948311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanH3_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 3 3 = q11EdgeS002G014082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH3 = N3.frac (15967866483170679764813806482716976463016358948311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7da1913d8eb0c47d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P03AtanH4 = N3.frac (13202958892397779564315775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2c5fe993c21647e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10580569262571261939129 : Int) * (13202958892397779564315775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15521646781321762203818096737448107599842717775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH4) = N3.frac (-15521646781321762203818096737448107599842717775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15521646781321762203818096737448107599842717775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15967866483170679764813806482716976463016358948311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH4)) = N3.frac (15967866483170679764813806482716976463016358948311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15967866483170679764813806482716976463016358948311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15967866483170679764813806482716976463016358948311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH4)) = q11EdgeS002G014082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P03AtanDown ^ 2) 3 2 q11EdgeS002G014082P03AtanH4 q11EdgeS002G014082P03AtanH3 q11EdgeS002G014082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a0c4261a4ab44cb : q11EdgeS002G014082P03AtanH2 = N3.frac (135202478401432205532963090566249844757890674967970616823454961234834917157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanH2_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 2 4 = q11EdgeS002G014082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH2 = N3.frac (135202478401432205532963090566249844757890674967970616823454961234834917157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a0c4261a4ab44cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P03AtanH3 = N3.frac (15967866483170679764813806482716976463016358948311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7da1913d8eb0c47d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10580569262571261939129 : Int) * (15967866483170679764813806482716976463016358948311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-168949117300677568990163398190976192165117018290408590381743252939361119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH3) = N3.frac (-168949117300677568990163398190976192165117018290408590381743252939361119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-168949117300677568990163398190976192165117018290408590381743252939361119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135202478401432205532963090566249844757890674967970616823454961234834917157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH3)) = N3.frac (135202478401432205532963090566249844757890674967970616823454961234834917157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135202478401432205532963090566249844757890674967970616823454961234834917157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135202478401432205532963090566249844757890674967970616823454961234834917157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH3)) = q11EdgeS002G014082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P03AtanDown ^ 2) 2 3 q11EdgeS002G014082P03AtanH3 q11EdgeS002G014082P03AtanH2 q11EdgeS002G014082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e836250b316e2aa : q11EdgeS002G014082P03AtanH1 = N3.frac (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanH1_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 1 5 = q11EdgeS002G014082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH1 = N3.frac (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e836250b316e2aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P03AtanH2 = N3.frac (135202478401432205532963090566249844757890674967970616823454961234834917157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a0c4261a4ab44cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10580569262571261939129 : Int) * (135202478401432205532963090566249844757890674967970616823454961234834917157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1430519187197648520625584505649377060103670640480430585387417198015156999520077947253305891736253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH2) = N3.frac (-1430519187197648520625584505649377060103670640480430585387417198015156999520077947253305891736253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1430519187197648520625584505649377060103670640480430585387417198015156999520077947253305891736253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH2)) = N3.frac (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH2)) = q11EdgeS002G014082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P03AtanDown ^ 2) 1 4 q11EdgeS002G014082P03AtanH2 q11EdgeS002G014082P03AtanH1 q11EdgeS002G014082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_369303660338ef87 : q11EdgeS002G014082P03AtanH0 = N3.frac (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanH0_exact : hsum (-q11EdgeS002G014082P03AtanDown ^ 2) 0 6 = q11EdgeS002G014082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge8 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (-10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P03AtanH0 = N3.frac (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_369303660338ef87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P03AtanH1 = N3.frac (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7e836250b316e2aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10580569262571261939129 : Int) * (818063451267957436160206603358329432941730229185870024673448767417509123426986377917080485795373001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2885192335772904629354301617942160405997636978505506483125397105777131189937032448959375537628043539497041794149037352043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH1) = N3.frac (-2885192335772904629354301617942160405997636978505506483125397105777131189937032448959375537628043539497041794149037352043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2885192335772904629354301617942160405997636978505506483125397105777131189937032448959375537628043539497041794149037352043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH1)) = N3.frac (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P03AtanDown ^ 2)) * q11EdgeS002G014082P03AtanH1)) = q11EdgeS002G014082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P03AtanDown ^ 2) 0 5 q11EdgeS002G014082P03AtanH1 q11EdgeS002G014082P03AtanH0 q11EdgeS002G014082P03AtanH1_exact hBridge33
theorem q11EdgeS002G014082P03AtanP0_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b382a2834e71c78 : q11EdgeS002G014082P03AtanP1 = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanP1_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP1 = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b382a2834e71c78
  have hBridge2 : q11EdgeS002G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge10 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10580569262571261939129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03AtanP0 * (q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10580569262571261939129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10580569262571261939129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P03AtanP0 * (q11EdgeS002G014082P03AtanDown ^ 2)) = q11EdgeS002G014082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03AtanDown ^ 2) 0 q11EdgeS002G014082P03AtanP0 q11EdgeS002G014082P03AtanP1 q11EdgeS002G014082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70c30cbaf9f0ec3b : q11EdgeS002G014082P03AtanP2 = N3.frac (111948445920067777671723965108693425301278641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanP2_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP2 = N3.frac (111948445920067777671723965108693425301278641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70c30cbaf9f0ec3b
  have hBridge2 : q11EdgeS002G014082P03AtanP1 = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b382a2834e71c78
  have hBridge3 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge10 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10580569262571261939129 : Int) * (10580569262571261939129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (111948445920067777671723965108693425301278641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03AtanP1 * (q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (111948445920067777671723965108693425301278641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111948445920067777671723965108693425301278641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (111948445920067777671723965108693425301278641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P03AtanP1 * (q11EdgeS002G014082P03AtanDown ^ 2)) = q11EdgeS002G014082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03AtanDown ^ 2) 1 q11EdgeS002G014082P03AtanP1 q11EdgeS002G014082P03AtanP2 q11EdgeS002G014082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a660d43ed5656700 : q11EdgeS002G014082P03AtanP3 = N3.frac (1184478285894490323688868418985660825824614821654914489500809843689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanP3_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP3 = N3.frac (1184478285894490323688868418985660825824614821654914489500809843689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a660d43ed5656700
  have hBridge2 : q11EdgeS002G014082P03AtanP2 = N3.frac (111948445920067777671723965108693425301278641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70c30cbaf9f0ec3b
  have hBridge3 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge10 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111948445920067777671723965108693425301278641 : Int) * (10580569262571261939129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1184478285894490323688868418985660825824614821654914489500809843689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03AtanP2 * (q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (1184478285894490323688868418985660825824614821654914489500809843689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1184478285894490323688868418985660825824614821654914489500809843689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1184478285894490323688868418985660825824614821654914489500809843689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P03AtanP2 * (q11EdgeS002G014082P03AtanDown ^ 2)) = q11EdgeS002G014082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03AtanDown ^ 2) 2 q11EdgeS002G014082P03AtanP2 q11EdgeS002G014082P03AtanP3 q11EdgeS002G014082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f3c9c18471cbb686 : q11EdgeS002G014082P03AtanP4 = N3.frac (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanP4_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP4 = N3.frac (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3c9c18471cbb686
  have hBridge2 : q11EdgeS002G014082P03AtanP3 = N3.frac (1184478285894490323688868418985660825824614821654914489500809843689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a660d43ed5656700
  have hBridge3 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge10 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1184478285894490323688868418985660825824614821654914489500809843689 : Int) * (10580569262571261939129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03AtanP3 * (q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P03AtanP3 * (q11EdgeS002G014082P03AtanDown ^ 2)) = q11EdgeS002G014082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03AtanDown ^ 2) 3 q11EdgeS002G014082P03AtanP3 q11EdgeS002G014082P03AtanP4 q11EdgeS002G014082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f04eaa08ed130e6d : q11EdgeS002G014082P03AtanP5 = N3.frac (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanP5_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP5 = N3.frac (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f04eaa08ed130e6d
  have hBridge2 : q11EdgeS002G014082P03AtanP4 = N3.frac (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f3c9c18471cbb686
  have hBridge3 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge10 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12532454543918339856435152236089850009978932427597661202328791308387769830039669522806881 : Int) * (10580569262571261939129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03AtanP4 * (q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P03AtanP4 * (q11EdgeS002G014082P03AtanDown ^ 2)) = q11EdgeS002G014082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03AtanDown ^ 2) 4 q11EdgeS002G014082P03AtanP4 q11EdgeS002G014082P03AtanP5 q11EdgeS002G014082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_770fb8d4b6be5144 : q11EdgeS002G014082P03AtanP6 = N3.frac (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanP6_exact : (q11EdgeS002G014082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P03AtanP6 = N3.frac (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_770fb8d4b6be5144
  have hBridge2 : q11EdgeS002G014082P03AtanP5 = N3.frac (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f04eaa08ed130e6d
  have hBridge3 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102861894123 : Int) * (102861894123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10580569262571261939129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P03AtanDown ^ 2) = (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanDown) := pow_two q11EdgeS002G014082P03AtanDown
  have hBridge10 : (q11EdgeS002G014082P03AtanDown ^ 2) = N3.frac (10580569262571261939129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132600503331953930007872102765676426621402493844390179559476671468607915173905050029424877437284802931044346649 : Int) * (10580569262571261939129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P03AtanP5 * (q11EdgeS002G014082P03AtanDown ^ 2)) = N3.frac (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P03AtanP5 * (q11EdgeS002G014082P03AtanDown ^ 2)) = q11EdgeS002G014082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P03AtanDown ^ 2) 5 q11EdgeS002G014082P03AtanP5 q11EdgeS002G014082P03AtanP6 q11EdgeS002G014082P03AtanP5_exact hBridge19
def q11EdgeS002G014082P03AtanSeries : QI := ⟨((1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Rat) / (5005 * 2 ^ 520)), ((1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G014082P03AtanShifted : QI := ⟨((1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Rat) / (5005 * 2 ^ 520)), ((1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G014082P03AtanPositive : QI := ⟨((484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G014082P03AtanValue : QI := ⟨((1624545449895 : Rat) / 1099511627776), ((1624545449897 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5d89ebf19b9ca5d5 : q11EdgeS002G014082P03AtanSeries.lo = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_519c71b88f0f7758 : q11EdgeS002G014082P03AtanSeries.hi = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanSeries_exact : atser q11EdgeS002G014082P03AtanRatio = q11EdgeS002G014082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P03AtanRatio q11EdgeS002G014082P03AtanDown q11EdgeS002G014082P03AtanUp q11EdgeS002G014082P03AtanH0 q11EdgeS002G014082P03AtanP6 q11EdgeS002G014082P03AtanSeries
    q11EdgeS002G014082P03AtanDown_exact q11EdgeS002G014082P03AtanUp_exact q11EdgeS002G014082P03AtanH0_exact q11EdgeS002G014082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03AtanDown = N3.frac (102861894123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P03AtanUp = N3.frac (25715473531) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G014082P03AtanH0 = N3.frac (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_369303660338ef87
  have hBridge7 : q11EdgeS002G014082P03AtanP6 = N3.frac (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_770fb8d4b6be5144
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102861894123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102861894123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G014082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (102861894123 : Int) * (991281010727686902388174579603217411210939093260745545956678455162372203286546827483454085475225021563325679415358747597717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (101965042371611757338146249454386184702129770230388431180239689999667132347979012398884600674484388307647197975789672035458246650517191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanH0) = N3.frac (101965042371611757338146249454386184702129770230388431180239689999667132347979012398884600674484388307647197975789672035458246650517191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102861894123 : Int) * (1402988809755549954904284416194610547809352817075204811548802390900456447550518582720347995890187932625391796320313119377800613128721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) = N3.frac (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) / (13 : Rat)) = N3.frac (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((101965042371611757338146249454386184702129770230388431180239689999667132347979012398884600674484388307647197975789672035458246650517191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanH0) - ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) / (13 : Rat))) = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((101965042371611757338146249454386184702129770230388431180239689999667132347979012398884600674484388307647197975789672035458246650517191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (144314086404829168973001928217688896731984679059141503854073079180252009740314145149524452870971750260285308374492829079647186304250983272406683 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1602486241474890328036558164456773625489172620043312777300911128627839393578018735309970839754811616920076575166305791974021927461108216673931050958036080903963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanH0) + ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) / (13 : Rat))) = N3.frac (1602486241474890328036558164456773625489172620043312777300911128627839393578018735309970839754811616920076575166305791974021927461108216673931050958036080903963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25715473531 : Int) * 1099511627776 - (102861894123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G014082P03AtanUp - q11EdgeS002G014082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1602486241474890328036558164456773625489172620043312777300911128627839393578018735309970839754811616920076575166305791974021927461108216673931050958036080903963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanH0) + ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P03AtanUp - q11EdgeS002G014082P03AtanDown)) = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G014082P03AtanSeries.lo = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d89ebf19b9ca5d5
  have hBridge52 : q11EdgeS002G014082P03AtanSeries.hi = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_519c71b88f0f7758
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanH0) - ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) / (13 : Rat))) = q11EdgeS002G014082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanH0) + ((q11EdgeS002G014082P03AtanDown * q11EdgeS002G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P03AtanUp - q11EdgeS002G014082P03AtanDown)) = q11EdgeS002G014082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_039b012289e565dd : q11EdgeS002G014082P03AtanShifted.lo = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4c3dce05130897c : q11EdgeS002G014082P03AtanShifted.hi = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanShifted_exact : atanS q11EdgeS002G014082P03AtanReduced = q11EdgeS002G014082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P03AtanReduced q11EdgeS002G014082P03AtanRatio q11EdgeS002G014082P03AtanIndex q11EdgeS002G014082P03AtanSeries q11EdgeS002G014082P03AtanShifted
    q11EdgeS002G014082P03AtanIndex_exact q11EdgeS002G014082P03AtanRatio_exact q11EdgeS002G014082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03AtanSeries.lo = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d89ebf19b9ca5d5
  have hBridge5 : q11EdgeS002G014082P03AtanSeries.hi = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_519c71b88f0f7758
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G014082P03AtanSeries.lo) = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G014082P03AtanSeries.hi) = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G014082P03AtanShifted.lo = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039b012289e565dd
  have hBridge17 : q11EdgeS002G014082P03AtanShifted.hi = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4c3dce05130897c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G014082P03AtanSeries.lo) = q11EdgeS002G014082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G014082P03AtanSeries.hi) = q11EdgeS002G014082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G014082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91b3723aa7a54b4a : q11EdgeS002G014082P03AtanPositive.lo = N3.frac (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2edb1a577e7a7f2b : q11EdgeS002G014082P03AtanPositive.hi = N3.frac (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P03AtanPositive_exact : atanP q11EdgeS002G014082P03AtanMagnitude = q11EdgeS002G014082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P03AtanMagnitude q11EdgeS002G014082P03AtanReduced q11EdgeS002G014082P03AtanShifted q11EdgeS002G014082P03AtanPositive
    q11EdgeS002G014082P03AtanReduced_exact q11EdgeS002G014082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03AtanMagnitude = N3.frac (34713149035966069599) (3247496589062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3247496589062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247496589062499999 rfl
  have hInt7 : (1 : Int) * 3247496589062500000 < (34713149035966069599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31465652446903569598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P03AtanShifted.lo = N3.frac (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039b012289e565dd
  have hBridge24 : q11EdgeS002G014082P03AtanShifted.hi = N3.frac (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4c3dce05130897c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1602486241490514679530889705574838519624287417403584511004949309237889474160943720862763766683513748965909352481960725764284567608699933792205888825994063234843 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P03AtanShifted.hi) = N3.frac (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1602486241474779206190026445996664414004444999592829149098035589669871757307049941262470797863046483091365926918605372286573567982716888340476777700916327758053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P03AtanShifted.lo) = N3.frac (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P03AtanPositive.lo = N3.frac (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91b3723aa7a54b4a
  have hBridge46 : q11EdgeS002G014082P03AtanPositive.hi = N3.frac (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2edb1a577e7a7f2b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P03AtanShifted.hi) = q11EdgeS002G014082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P03AtanShifted.lo) = q11EdgeS002G014082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P03AtanValue_exact : atanI q11EdgeS002G014082P03AtanArgument = q11EdgeS002G014082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P03AtanArgument q11EdgeS002G014082P03AtanMagnitude q11EdgeS002G014082P03AtanPositive q11EdgeS002G014082P03AtanValue
    q11EdgeS002G014082P03AtanMagnitude_exact q11EdgeS002G014082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03AtanArgument = N3.frac (34713149035966069599) (3247496589062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3247496589062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247496589062499999 rfl
  have hInt7 : (0 : Int) * 3247496589062500000 ≤ (34713149035966069599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34713149035966069599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P03AtanPositive.lo = N3.frac (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91b3723aa7a54b4a
  have hBridge10 : q11EdgeS002G014082P03AtanPositive.hi = N3.frac (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2edb1a577e7a7f2b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1624545449895 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 277912488769312966910312398097486153637364114870321149016885618435772505873334237429598510557397498181834511705565874636814359004691044139076055541717825528901416527748661248 rfl
  have hInt13 : (484132177881044405137497262253554309944817824186500078041485359672100611333243653431134418915646758723856082964235097103891253979620914485944407672094842842077470211305718673 : Int) * 1099511627776 < ((1624545449895 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49753911081090834278007890554956521499521753938589636410391847510650487146773685514216825684425507948969245375602888471208288375552083705562130069978712071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P03AtanPositive.lo) = N3.frac (1624545449895) 1099511627776 := root129_rdn_cert (1624545449895 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1624545449897 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 280242884597654914565957760611020758944557669690916297952770481738662520890142083264452593224623322837446716392111227022749435383626594564848018631711318207319828135344603135 rfl
  have hInt17 : (484132177881344535474769125052255755708950389714592677806080344275239741463800561154243703848789047641907363044403474095103420188312872907421126574681287505745050482625920111 : Int) * 1099511627776 ≤ (1624545449897 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47423515252748886622362528041421916192328199117994487474506984207760472129965839679362743017199683293357040689057536085273211996616533279790166979985219392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G014082P03AtanPositive.hi) = N3.frac (1624545449897) 1099511627776 := root129_rup_cert (1624545449897 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P03AtanValue.lo = N3.frac (1624545449895) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G014082P03AtanValue.hi = N3.frac (1624545449897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624545449895 : Int) * 1099511627776 = (1624545449895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P03AtanPositive.lo) = q11EdgeS002G014082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624545449897 : Int) * 1099511627776 = (1624545449897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P03AtanPositive.hi) = q11EdgeS002G014082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P03 : EV := ⟨⟨((-34938858521 : Rat) / 68719476736), ((-69877717041 : Rat) / 137438953472)⟩, ⟨((1262682985765 : Rat) / 2199023255552), ((315670746443 : Rat) / 549755813888)⟩, ⟨((1624545449895 : Rat) / 1099511627776), ((1624545449897 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G014082P03AtU_exact : edge q11EdgeS002G014082P03U q11EdgeS002G014082Y = q11EdgeS002G014082P03 := by
  refine q11Edge082_exact q11EdgeS002G014082P03U q11EdgeS002G014082Y q11EdgeS002G014082P03LogArgument q11EdgeS002G014082P03AtanArgument q11EdgeS002G014082P03LogValue q11EdgeS002G014082P03AtanValue q11EdgeS002G014082P03
    q11EdgeS002G014082P03LogArgument_exact q11EdgeS002G014082P03AtanArgument_exact q11EdgeS002G014082P03LogValue_exact q11EdgeS002G014082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P03U = N3.frac (34713149035966069599) (19634216607370911250) := rfl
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
  have hInt17 : 0 < (19634216607370911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19634216607370911249 rfl
  have hInt18 : (0 : Int) * 19634216607370911250 ≤ (34713149035966069599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34713149035966069599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P03LogValue.lo = N3.frac (1262682985765) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P03LogValue.hi = N3.frac (315670746443) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1262682985765 : Int) * (2199023255552 : Int) = (1262682985765 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) = N3.frac (1262682985765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315670746443 : Int) * (549755813888 : Int) = (315670746443 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) = N3.frac (315670746443) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P03AtanValue.lo = N3.frac (1624545449895) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G014082P03AtanValue.hi = N3.frac (1624545449897) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1262682985765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936340269787 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) - (1 : Rat)) = N3.frac (-936340269787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43176098924153925816559861760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34713149035966069599 : Int) * (-936340269787 : Int) * (43176098924153925816559861760000 : Int) = (-32503319333492808574505678905413 : Int) * 19634216607370911250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32503319333492808574505678905413) (43176098924153925816559861760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (1624545449895 : Int) * (1079402473103848145413996544 : Int) = (263785290365550849938671875 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.lo) = N3.frac (263785290365550849938671875) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43176098924153925816559861760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43176098924153925816559861760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32503319333492808574505678905413 : Int) * 1079402473103848145413996544 + (263785290365550849938671875 : Int) * 43176098924153925816559861760000) * (43176098924153925816559861760000 : Int) = (-21951907718870774576958803905413 : Int) * 43176098924153925816559861760000 * 1079402473103848145413996544 := rfl
  have hBridge57 : ((q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.lo)) = N3.frac (-21951907718870774576958803905413) (43176098924153925816559861760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315670746443 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-234085067445 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) - (1 : Rat)) = N3.frac (-234085067445) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19634216607370911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2158804946207696290827993088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34713149035966069599 : Int) * (-234085067445 : Int) * (2158804946207696290827993088000 : Int) = (-1625165966662490826562695820911 : Int) * 19634216607370911250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1625165966662490826562695820911) (2158804946207696290827993088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (1624545449897 : Int) * (1079402473103848145413996544 : Int) = (263785290365875599597578125 : Int) * 15707373285896729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.hi) = N3.frac (263785290365875599597578125) (1079402473103848145413996544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2158804946207696290827993088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079402473103848145413996544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2158804946207696290827993088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1625165966662490826562695820911 : Int) * 1079402473103848145413996544 + (263785290365875599597578125 : Int) * 2158804946207696290827993088000) * (2158804946207696290827993088000 : Int) = (-1097595385930739627367539570911 : Int) * 2158804946207696290827993088000 * 1079402473103848145413996544 := rfl
  have hBridge77 : ((q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.hi)) = N3.frac (-1097595385930739627367539570911) (2158804946207696290827993088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43176098924153925816559861760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-559021736336 : Int) * 43176098924153925816559861760000 ≤ (-21951907718870774576958803905413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31284831998298277624695343808512 rfl
  have hInt80 : (-21951907718870774576958803905413 : Int) * 1099511627776 < ((-559021736336 : Int)+1) * 43176098924153925816559861760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11891266925855648191864517951487 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.lo))) = N3.frac (-559021736336) 1099511627776 := root129_rdn_cert (-559021736336 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2158804946207696290827993088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-559021736328 : Int)-1) * 2158804946207696290827993088000 < (-1097595385930739627367539570911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525367879246541695724304728063 rfl
  have hInt84 : (-1097595385930739627367539570911 : Int) * 1099511627776 ≤ (-559021736328 : Int) * 2158804946207696290827993088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633437066961154595103688359936 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.hi))) = N3.frac (-559021736328) 1099511627776 := root129_rup_cert (-559021736328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P03.g.lo = N3.frac (-34938858521) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-559021736336 : Int) * 68719476736 = (-34938858521 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.lo))) = q11EdgeS002G014082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P03.g.hi = N3.frac (-69877717041) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-559021736328 : Int) * 137438953472 = (-69877717041 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P03AtanValue.hi))) = q11EdgeS002G014082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P03.l.lo = N3.frac (1262682985765) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1262682985765 : Int) * 2199023255552 = (1262682985765 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.lo) = q11EdgeS002G014082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P03.l.hi = N3.frac (315670746443) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315670746443 : Int) * 549755813888 = (315670746443 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P03LogValue.hi) = q11EdgeS002G014082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P03.a.lo = N3.frac (1624545449895) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1624545449895 : Int) * 1099511627776 = (1624545449895 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G014082P03AtanValue.lo = q11EdgeS002G014082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P03.a.hi = N3.frac (1624545449897) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1624545449897 : Int) * 1099511627776 = (1624545449897 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G014082P03AtanValue.hi = q11EdgeS002G014082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P03_exact : edge (q11EdgeS002G014082X - pinnedEdge 3) q11EdgeS002G014082Y = q11EdgeS002G014082P03 := by
  rw [q11EdgeS002G014082P03U_exact]
  exact q11EdgeS002G014082P03AtU_exact

end Li2Lean.P0.Q11Data
end
