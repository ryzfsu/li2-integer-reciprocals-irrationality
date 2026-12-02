/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082P07U : Rat := ((12319415916256744283 : Rat) / 9917958719215225625)
def q11EdgeS003G016082P07LogArgument : Rat := ((159569309854991137917778185645353184089 : Rat) / 98365905156057318689088270819656640625)
def q11EdgeS003G016082P07AtanArgument : Rat := ((12319415916256744283 : Rat) / 2793080975781250000)
theorem q11EdgeS003G016082P07U_exact : q11EdgeS003G016082X - pinnedEdge 7 = q11EdgeS003G016082P07U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (36 : Int) * 79343669753721805000) * (9917958719215225625 : Int) = (12319415916256744283 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 7) = N3.frac (12319415916256744283) (9917958719215225625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P07U = N3.frac (12319415916256744283) (9917958719215225625) := rfl
  have hInt9 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12319415916256744283 : Int) * 9917958719215225625 = (12319415916256744283 : Int) * 9917958719215225625 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 7) = q11EdgeS003G016082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P07LogArgument_exact : q11EdgeS003G016082P07U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P07LogArgument := by
  have hBridge1 : q11EdgeS003G016082P07U = N3.frac (12319415916256744283) (9917958719215225625) := rfl
  have hInt2 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12319415916256744283 : Int) * (12319415916256744283 : Int) * (98365905156057318689088270819656640625 : Int) = (151768008517719998268730334082853184089 : Int) * 9917958719215225625 * 9917958719215225625 := rfl
  have hBridge6 : (q11EdgeS003G016082P07U * q11EdgeS003G016082P07U) = N3.frac (151768008517719998268730334082853184089) (98365905156057318689088270819656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07U ^ 2) = (q11EdgeS003G016082P07U * q11EdgeS003G016082P07U) := pow_two q11EdgeS003G016082P07U
  have hBridge8 : (q11EdgeS003G016082P07U ^ 2) = N3.frac (151768008517719998268730334082853184089) (98365905156057318689088270819656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((151768008517719998268730334082853184089 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 98365905156057318689088270819656640625) * (98365905156057318689088270819656640625 : Int) = (159569309854991137917778185645353184089 : Int) * 98365905156057318689088270819656640625 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P07U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P07LogArgument = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := rfl
  have hInt23 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159569309854991137917778185645353184089 : Int) * 98365905156057318689088270819656640625 = (159569309854991137917778185645353184089 : Int) * 98365905156057318689088270819656640625 := rfl
  have hBridge26 : ((q11EdgeS003G016082P07U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P07AtanArgument_exact : q11EdgeS003G016082P07U / q11EdgeS003G016082Y = q11EdgeS003G016082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P07U = N3.frac (12319415916256744283) (9917958719215225625) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2793080975781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12319415916256744283 : Int) * 15868733950744361 * (2793080975781250000 : Int) = (12319415916256744283 : Int) * 9917958719215225625 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P07U / q11EdgeS003G016082Y) = N3.frac (12319415916256744283) (2793080975781250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P07AtanArgument = N3.frac (12319415916256744283) (2793080975781250000) := rfl
  have hInt10 : (2793080975781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2793080975781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12319415916256744283 : Int) * 2793080975781250000 = (12319415916256744283 : Int) * 2793080975781250000 := rfl
  have hBridge13 : (q11EdgeS003G016082P07U / q11EdgeS003G016082Y) = q11EdgeS003G016082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P07LogK : Int := 1
def q11EdgeS003G016082P07LogDown : Rat := ((445907327705 : Rat) / 549755813888)
def q11EdgeS003G016082P07LogUp : Rat := ((891814655411 : Rat) / 1099511627776)
def q11EdgeS003G016082P07LogY : Rat := ((-103848486183 : Rat) / 995663141593)
theorem q11EdgeS003G016082P07LogK_exact : logRed q11EdgeS003G016082P07LogArgument = q11EdgeS003G016082P07LogK := by
  have hBridge1 : q11EdgeS003G016082P07LogArgument = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := rfl
  have hInt2 : (98365905156057318689088270819656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (29013246853785101301401338690145092559 : Int) * 159569309854991137917778185645353184089 + (-47065329900295152104881241894876881494 : Int) * 98365905156057318689088270819656640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P07LogArgument.num = (159569309854991137917778185645353184089 : Int) ∧ q11EdgeS003G016082P07LogArgument.den = (98365905156057318689088270819656640625 : Nat) := N3.canonical hInt2 (29013246853785101301401338690145092559) (-47065329900295152104881241894876881494) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 159569309854991137917778185645353184089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (159569309854991137917778185645353184089 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 159569309854991137917778185645353184089 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 98365905156057318689088270819656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98365905156057318689088270819656640625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98365905156057318689088270819656640625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159569309854991137917778185645353184089 : Int) * 1 * (98365905156057318689088270819656640625 : Int) = (159569309854991137917778185645353184089 : Int) * 98365905156057318689088270819656640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P07LogArgument / pow2z (0 : Int)) = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98365905156057318689088270819656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98365905156057318689088270819656640624 rfl
  have hInt41 : (4 : Int) * 98365905156057318689088270819656640625 < (159569309854991137917778185645353184089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85244308940744138996981473657432989766 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 159569309854991137917778185645353184089 : Int) - (Nat.log2 98365905156057318689088270819656640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G016082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G016082P07LogDown_exact : rdn (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK) = q11EdgeS003G016082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogArgument = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := rfl
  have hInt10 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196731810312114637378176541639313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159569309854991137917778185645353184089 : Int) * 1 * (196731810312114637378176541639313281250 : Int) = (159569309854991137917778185645353184089 : Int) * 98365905156057318689088270819656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK) = N3.frac (159569309854991137917778185645353184089) (196731810312114637378176541639313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196731810312114637378176541639313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (891814655410 : Int) * 196731810312114637378176541639313281250 ≤ (159569309854991137917778185645353184089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70224688195189812016506061115809593564 rfl
  have hInt18 : (159569309854991137917778185645353184089 : Int) * 1099511627776 < ((891814655410 : Int)+1) * 196731810312114637378176541639313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126507122116924825361670480523503687685 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK)) = N3.frac (891814655410) 1099511627776 := root129_rdn_cert (891814655410 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P07LogDown = N3.frac (445907327705) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (891814655410 : Int) * 549755813888 = (445907327705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK)) = q11EdgeS003G016082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P07LogUp_exact : rup (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK) = q11EdgeS003G016082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogArgument = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := rfl
  have hInt10 : (98365905156057318689088270819656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196731810312114637378176541639313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159569309854991137917778185645353184089 : Int) * 1 * (196731810312114637378176541639313281250 : Int) = (159569309854991137917778185645353184089 : Int) * 98365905156057318689088270819656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK) = N3.frac (159569309854991137917778185645353184089) (196731810312114637378176541639313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196731810312114637378176541639313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((891814655411 : Int)-1) * 196731810312114637378176541639313281250 < (159569309854991137917778185645353184089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70224688195189812016506061115809593563 rfl
  have hInt18 : (159569309854991137917778185645353184089 : Int) * 1099511627776 ≤ (891814655411 : Int) * 196731810312114637378176541639313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126507122116924825361670480523503687686 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK)) = N3.frac (891814655411) 1099511627776 := root129_rup_cert (891814655411 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P07LogUp = N3.frac (891814655411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (891814655411 : Int) * 1099511627776 = (891814655411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P07LogArgument / pow2z q11EdgeS003G016082P07LogK)) = q11EdgeS003G016082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P07LogY_exact : logCoordinate q11EdgeS003G016082P07LogDown = q11EdgeS003G016082P07LogY := by
  have hBridge1 : q11EdgeS003G016082P07LogDown = N3.frac (445907327705) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((445907327705 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-103848486183 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P07LogDown - (1 : Rat)) = N3.frac (-103848486183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((445907327705 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (995663141593 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P07LogDown + (1 : Rat)) = N3.frac (995663141593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-103848486183 : Int) * 549755813888 * (995663141593 : Int) = (-103848486183 : Int) * 549755813888 * (995663141593 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P07LogDown - (1 : Rat)) / (q11EdgeS003G016082P07LogDown + (1 : Rat))) = N3.frac (-103848486183) (995663141593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P07LogDown = ((q11EdgeS003G016082P07LogDown - (1 : Rat)) / (q11EdgeS003G016082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P07LogDown = N3.frac (-103848486183) (995663141593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt23 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-103848486183 : Int) * 995663141593 = (-103848486183 : Int) * 995663141593 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P07LogDown = q11EdgeS003G016082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P07LogH0 : Rat := ((369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348 : Rat) / 368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865)
def q11EdgeS003G016082P07LogH1 : Rat := ((374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641 : Rat) / 1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155)
def q11EdgeS003G016082P07LogH2 : Rat := ((75605871069940124449429296523662966344846098574593274974682334347913769568 : Rat) / 375089849205425305560050854583868947326898241496427780220967516815816822865)
def q11EdgeS003G016082P07LogH3 : Rat := ((10902699026374861884476847468349256355462746357591 : Rat) / 75672911968065987109358861896570703382833470274477)
def q11EdgeS003G016082P07LogH4 : Rat := ((11001856579537772709539540 : Rat) / 98143164061157394291187251)
def q11EdgeS003G016082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P07LogP1 : Rat := ((10784508082500741909489 : Rat) / 991345091526842366577649)
def q11EdgeS003G016082P07LogP2 : Rat := ((116305614581523829064011208440114689868241121 : Rat) / 982765090494363468952712492163255888088746367201)
def q11EdgeS003G016082P07LogP3 : Rat := ((1254298840494659877946259296585871294014971307460022022747409897169 : Rat) / 974259348585520274181950271646412850199735692198513714859655887833290449)
def q11EdgeS003G016082P07LogP4 : Rat := ((13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641 : Rat) / 965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401)
def q11EdgeS003G016082P07LogP5 : Rat := ((145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449 : Rat) / 957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249)
def q11EdgeS003G016082P07LogP6 : Rat := ((1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561 : Rat) / 949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601)
theorem q11EdgeS003G016082P07LogH6_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 6 0 = q11EdgeS003G016082P07LogH6 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P07LogH5_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 5 1 = q11EdgeS003G016082P07LogH5 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10784508082500741909489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 991345091526842366577649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH6)) = q11EdgeS003G016082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 5 0 q11EdgeS003G016082P07LogH6 q11EdgeS003G016082P07LogH5 q11EdgeS003G016082P07LogH6_exact hBridge32
theorem q11EdgeS003G016082P07LogH4_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 4 2 = q11EdgeS003G016082P07LogH4 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH4 = N3.frac (11001856579537772709539540) (98143164061157394291187251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10904796006795266032354139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10784508082500741909489 : Int) * (1 : Int) * (10904796006795266032354139 : Int) = (10784508082500741909489 : Int) * 991345091526842366577649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH5) = N3.frac (10784508082500741909489) (10904796006795266032354139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10904796006795266032354139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98143164061157394291187251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10904796006795266032354139 + (10784508082500741909489 : Int) * 9) * (98143164061157394291187251 : Int) = (11001856579537772709539540 : Int) * 9 * 10904796006795266032354139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH5)) = N3.frac (11001856579537772709539540) (98143164061157394291187251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98143164061157394291187251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98143164061157394291187251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11001856579537772709539540 : Int) * 98143164061157394291187251 = (11001856579537772709539540 : Int) * 98143164061157394291187251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH5)) = q11EdgeS003G016082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 4 1 q11EdgeS003G016082P07LogH5 q11EdgeS003G016082P07LogH4 q11EdgeS003G016082P07LogH5_exact hBridge32
theorem q11EdgeS003G016082P07LogH3_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 3 3 = q11EdgeS003G016082P07LogH3 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH3 = N3.frac (10902699026374861884476847468349256355462746357591) (75672911968065987109358861896570703382833470274477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P07LogH4 = N3.frac (11001856579537772709539540) (98143164061157394291187251) := rfl
  have hInt19 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98143164061157394291187251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10810415995437998158479837413795814768976210039211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10784508082500741909489 : Int) * (11001856579537772709539540 : Int) * (10810415995437998158479837413795814768976210039211 : Int) = (13183290133837675142430007793348798069505188340 : Int) * 991345091526842366577649 * 98143164061157394291187251 := rfl
  have hBridge23 : ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH4) = N3.frac (13183290133837675142430007793348798069505188340) (10810415995437998158479837413795814768976210039211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10810415995437998158479837413795814768976210039211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75672911968065987109358861896570703382833470274477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10810415995437998158479837413795814768976210039211 + (13183290133837675142430007793348798069505188340 : Int) * 7) * (75672911968065987109358861896570703382833470274477 : Int) = (10902699026374861884476847468349256355462746357591 : Int) * 7 * 10810415995437998158479837413795814768976210039211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH4)) = N3.frac (10902699026374861884476847468349256355462746357591) (75672911968065987109358861896570703382833470274477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75672911968065987109358861896570703382833470274477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75672911968065987109358861896570703382833470274477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10902699026374861884476847468349256355462746357591 : Int) * 75672911968065987109358861896570703382833470274477 = (10902699026374861884476847468349256355462746357591 : Int) * 75672911968065987109358861896570703382833470274477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH4)) = q11EdgeS003G016082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 3 2 q11EdgeS003G016082P07LogH4 q11EdgeS003G016082P07LogH3 q11EdgeS003G016082P07LogH4_exact hBridge32
theorem q11EdgeS003G016082P07LogH2_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 2 4 = q11EdgeS003G016082P07LogH2 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH2 = N3.frac (75605871069940124449429296523662966344846098574593274974682334347913769568) (375089849205425305560050854583868947326898241496427780220967516815816822865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P07LogH3 = N3.frac (10902699026374861884476847468349256355462746357591) (75672911968065987109358861896570703382833470274477) := rfl
  have hInt19 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75672911968065987109358861896570703382833470274477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75017969841085061112010170916773789465379648299285556044193503363163364573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10784508082500741909489 : Int) * (10902699026374861884476847468349256355462746357591 : Int) * (75017969841085061112010170916773789465379648299285556044193503363163364573 : Int) = (117580245771012667483825121377835375893290055061543786097766196950080999 : Int) * 991345091526842366577649 * 75672911968065987109358861896570703382833470274477 := rfl
  have hBridge23 : ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH3) = N3.frac (117580245771012667483825121377835375893290055061543786097766196950080999) (75017969841085061112010170916773789465379648299285556044193503363163364573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75017969841085061112010170916773789465379648299285556044193503363163364573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (375089849205425305560050854583868947326898241496427780220967516815816822865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75017969841085061112010170916773789465379648299285556044193503363163364573 + (117580245771012667483825121377835375893290055061543786097766196950080999 : Int) * 5) * (375089849205425305560050854583868947326898241496427780220967516815816822865 : Int) = (75605871069940124449429296523662966344846098574593274974682334347913769568 : Int) * 5 * 75017969841085061112010170916773789465379648299285556044193503363163364573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH3)) = N3.frac (75605871069940124449429296523662966344846098574593274974682334347913769568) (375089849205425305560050854583868947326898241496427780220967516815816822865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375089849205425305560050854583868947326898241496427780220967516815816822865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375089849205425305560050854583868947326898241496427780220967516815816822865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75605871069940124449429296523662966344846098574593274974682334347913769568 : Int) * 375089849205425305560050854583868947326898241496427780220967516815816822865 = (75605871069940124449429296523662966344846098574593274974682334347913769568 : Int) * 375089849205425305560050854583868947326898241496427780220967516815816822865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH3)) = q11EdgeS003G016082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 2 3 q11EdgeS003G016082P07LogH3 q11EdgeS003G016082P07LogH2 q11EdgeS003G016082P07LogH3_exact hBridge32
theorem q11EdgeS003G016082P07LogH1_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 1 5 = q11EdgeS003G016082P07LogH1 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH1 = N3.frac (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641) (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P07LogH2 = N3.frac (75605871069940124449429296523662966344846098574593274974682334347913769568) (375089849205425305560050854583868947326898241496427780220967516815816822865) := rfl
  have hInt19 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (375089849205425305560050854583868947326898241496427780220967516815816822865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371843480891341851068771184723268198360603421707165932503735877647732498687685692016939270501144385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10784508082500741909489 : Int) * (75605871069940124449429296523662966344846098574593274974682334347913769568 : Int) * (371843480891341851068771184723268198360603421707165932503735877647732498687685692016939270501144385 : Int) = (815372127638278287629097010032723285547643732564062032081383737770062717977751921212996258630752 : Int) * 991345091526842366577649 * 375089849205425305560050854583868947326898241496427780220967516815816822865 := rfl
  have hBridge23 : ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH2) = N3.frac (815372127638278287629097010032723285547643732564062032081383737770062717977751921212996258630752) (371843480891341851068771184723268198360603421707165932503735877647732498687685692016939270501144385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371843480891341851068771184723268198360603421707165932503735877647732498687685692016939270501144385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 371843480891341851068771184723268198360603421707165932503735877647732498687685692016939270501144385 + (815372127638278287629097010032723285547643732564062032081383737770062717977751921212996258630752 : Int) * 3) * (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 : Int) = (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641 : Int) * 3 * 371843480891341851068771184723268198360603421707165932503735877647732498687685692016939270501144385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH2)) = N3.frac (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641) (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641 : Int) * 1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 = (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641 : Int) * 1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH2)) = q11EdgeS003G016082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 1 4 q11EdgeS003G016082P07LogH2 q11EdgeS003G016082P07LogH1 q11EdgeS003G016082P07LogH2_exact hBridge32
theorem q11EdgeS003G016082P07LogH0_exact : hsum (q11EdgeS003G016082P07LogY ^ 2) 0 6 = q11EdgeS003G016082P07LogH0 := by
  have hBridge1 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt2 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge6 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge8 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P07LogH0 = N3.frac (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348) (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P07LogH1 = N3.frac (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641) (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155) := rfl
  have hInt19 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10784508082500741909489 : Int) * (374289597274256685931658475753366368217246352904858118599980028861042686841618947780578259277036641 : Int) * (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) = (1345509729000056295871162211320841421617077702576121192213299654180962046066526147052197842078154289337871872754586195483 : Int) * 991345091526842366577649 * 1115530442674025553206313554169804595081810265121497797511207632943197496063057076050817811503433155 := rfl
  have hBridge23 : ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH1) = N3.frac (1345509729000056295871162211320841421617077702576121192213299654180962046066526147052197842078154289337871872754586195483) (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 + (1345509729000056295871162211320841421617077702576121192213299654180962046066526147052197842078154289337871872754586195483 : Int) * 1) * (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) = (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348 : Int) * 1 * 368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH1)) = N3.frac (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348) (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348 : Int) * 368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 = (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348 : Int) * 368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P07LogY ^ 2) * q11EdgeS003G016082P07LogH1)) = q11EdgeS003G016082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 0 5 q11EdgeS003G016082P07LogH1 q11EdgeS003G016082P07LogH0 q11EdgeS003G016082P07LogH1_exact hBridge32
theorem q11EdgeS003G016082P07LogP0_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P07LogP0 := by
  have hBridge1 : q11EdgeS003G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P07LogP1_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P07LogP1 := by
  have hBridge1 : q11EdgeS003G016082P07LogP1 = N3.frac (10784508082500741909489) (991345091526842366577649) := rfl
  have hBridge2 : q11EdgeS003G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt4 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge8 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge10 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10784508082500741909489 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 1 * 991345091526842366577649 := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogP0 * (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10784508082500741909489 : Int) * 991345091526842366577649 = (10784508082500741909489 : Int) * 991345091526842366577649 := rfl
  have hBridge19 : (q11EdgeS003G016082P07LogP0 * (q11EdgeS003G016082P07LogY ^ 2)) = q11EdgeS003G016082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 0 q11EdgeS003G016082P07LogP0 q11EdgeS003G016082P07LogP1 q11EdgeS003G016082P07LogP0_exact hBridge19
theorem q11EdgeS003G016082P07LogP2_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P07LogP2 := by
  have hBridge1 : q11EdgeS003G016082P07LogP2 = N3.frac (116305614581523829064011208440114689868241121) (982765090494363468952712492163255888088746367201) := rfl
  have hBridge2 : q11EdgeS003G016082P07LogP1 = N3.frac (10784508082500741909489) (991345091526842366577649) := rfl
  have hBridge3 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt4 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge8 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge10 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge9.trans hBridge8
  have hInt11 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (982765090494363468952712492163255888088746367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10784508082500741909489 : Int) * (10784508082500741909489 : Int) * (982765090494363468952712492163255888088746367201 : Int) = (116305614581523829064011208440114689868241121 : Int) * 991345091526842366577649 * 991345091526842366577649 := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogP1 * (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (116305614581523829064011208440114689868241121) (982765090494363468952712492163255888088746367201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (982765090494363468952712492163255888088746367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982765090494363468952712492163255888088746367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116305614581523829064011208440114689868241121 : Int) * 982765090494363468952712492163255888088746367201 = (116305614581523829064011208440114689868241121 : Int) * 982765090494363468952712492163255888088746367201 := rfl
  have hBridge19 : (q11EdgeS003G016082P07LogP1 * (q11EdgeS003G016082P07LogY ^ 2)) = q11EdgeS003G016082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 1 q11EdgeS003G016082P07LogP1 q11EdgeS003G016082P07LogP2 q11EdgeS003G016082P07LogP1_exact hBridge19
theorem q11EdgeS003G016082P07LogP3_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P07LogP3 := by
  have hBridge1 : q11EdgeS003G016082P07LogP3 = N3.frac (1254298840494659877946259296585871294014971307460022022747409897169) (974259348585520274181950271646412850199735692198513714859655887833290449) := rfl
  have hBridge2 : q11EdgeS003G016082P07LogP2 = N3.frac (116305614581523829064011208440114689868241121) (982765090494363468952712492163255888088746367201) := rfl
  have hBridge3 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt4 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge8 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge10 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge9.trans hBridge8
  have hInt11 : (982765090494363468952712492163255888088746367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (974259348585520274181950271646412850199735692198513714859655887833290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116305614581523829064011208440114689868241121 : Int) * (10784508082500741909489 : Int) * (974259348585520274181950271646412850199735692198513714859655887833290449 : Int) = (1254298840494659877946259296585871294014971307460022022747409897169 : Int) * 982765090494363468952712492163255888088746367201 * 991345091526842366577649 := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogP2 * (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (1254298840494659877946259296585871294014971307460022022747409897169) (974259348585520274181950271646412850199735692198513714859655887833290449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (974259348585520274181950271646412850199735692198513714859655887833290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (974259348585520274181950271646412850199735692198513714859655887833290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1254298840494659877946259296585871294014971307460022022747409897169 : Int) * 974259348585520274181950271646412850199735692198513714859655887833290449 = (1254298840494659877946259296585871294014971307460022022747409897169 : Int) * 974259348585520274181950271646412850199735692198513714859655887833290449 := rfl
  have hBridge19 : (q11EdgeS003G016082P07LogP2 * (q11EdgeS003G016082P07LogY ^ 2)) = q11EdgeS003G016082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 2 q11EdgeS003G016082P07LogP2 q11EdgeS003G016082P07LogP3 q11EdgeS003G016082P07LogP2_exact hBridge19
theorem q11EdgeS003G016082P07LogP4_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P07LogP4 := by
  have hBridge1 : q11EdgeS003G016082P07LogP4 = N3.frac (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641) (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401) := rfl
  have hBridge2 : q11EdgeS003G016082P07LogP3 = N3.frac (1254298840494659877946259296585871294014971307460022022747409897169) (974259348585520274181950271646412850199735692198513714859655887833290449) := rfl
  have hBridge3 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt4 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge8 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge10 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge9.trans hBridge8
  have hInt11 : (974259348585520274181950271646412850199735692198513714859655887833290449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1254298840494659877946259296585871294014971307460022022747409897169 : Int) * (10784508082500741909489 : Int) * (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 : Int) = (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641 : Int) * 974259348585520274181950271646412850199735692198513714859655887833290449 * 991345091526842366577649 := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogP3 * (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641) (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641 : Int) * 965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 = (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641 : Int) * 965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 := rfl
  have hBridge19 : (q11EdgeS003G016082P07LogP3 * (q11EdgeS003G016082P07LogY ^ 2)) = q11EdgeS003G016082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 3 q11EdgeS003G016082P07LogP3 q11EdgeS003G016082P07LogP4 q11EdgeS003G016082P07LogP3_exact hBridge19
theorem q11EdgeS003G016082P07LogP5_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P07LogP5 := by
  have hBridge1 : q11EdgeS003G016082P07LogP5 = N3.frac (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449) (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249) := rfl
  have hBridge2 : q11EdgeS003G016082P07LogP4 = N3.frac (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641) (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401) := rfl
  have hBridge3 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt4 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge8 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge10 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge9.trans hBridge8
  have hInt11 : (965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13526995983185968328011701570288369537213383464524562466068508218786399645695382195336641 : Int) * (10784508082500741909489 : Int) * (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 : Int) = (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449 : Int) * 965827223094394418360444635644852463274294601836794629879833448435668827760222576667374728574401 * 991345091526842366577649 := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogP4 * (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449) (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449 : Int) * 957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 = (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449 : Int) * 957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 := rfl
  have hBridge19 : (q11EdgeS003G016082P07LogP4 * (q11EdgeS003G016082P07LogY ^ 2)) = q11EdgeS003G016082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 4 q11EdgeS003G016082P07LogP4 q11EdgeS003G016082P07LogP5 q11EdgeS003G016082P07LogP4_exact hBridge19
theorem q11EdgeS003G016082P07LogP6_exact : (q11EdgeS003G016082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P07LogP6 := by
  have hBridge1 : q11EdgeS003G016082P07LogP6 = N3.frac (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561) (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601) := rfl
  have hBridge2 : q11EdgeS003G016082P07LogP5 = N3.frac (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449) (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249) := rfl
  have hBridge3 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hInt4 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge8 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge10 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge9.trans hBridge8
  have hInt11 : (957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145881997512624145340708797293707068475722551642162993082902085351986754786848577736495886314955084405507286449 : Int) * (10784508082500741909489 : Int) * (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 : Int) = (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561 : Int) * 957468076877628436179596784423272442912864230826676795077192640122710252517063852111630882694610767815568574459040163249 * 991345091526842366577649 := rfl
  have hBridge15 : (q11EdgeS003G016082P07LogP5 * (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561) (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561 : Int) * 949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 = (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561 : Int) * 949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 := rfl
  have hBridge19 : (q11EdgeS003G016082P07LogP5 * (q11EdgeS003G016082P07LogY ^ 2)) = q11EdgeS003G016082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07LogY ^ 2) 5 q11EdgeS003G016082P07LogP5 q11EdgeS003G016082P07LogP6 q11EdgeS003G016082P07LogP5_exact hBridge19
def q11EdgeS003G016082P07LogPositive : QI := ⟨((66490783253 : Rat) / 137438953472), ((531926266027 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P07LogPositive_exact : logPos q11EdgeS003G016082P07LogArgument q11EdgeS003G016082P07LogK = q11EdgeS003G016082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P07LogArgument q11EdgeS003G016082P07LogK q11EdgeS003G016082P07LogDown q11EdgeS003G016082P07LogUp q11EdgeS003G016082P07LogY q11EdgeS003G016082P07LogH0 q11EdgeS003G016082P07LogP6 q11EdgeS003G016082P07LogPositive
    q11EdgeS003G016082P07LogDown_exact q11EdgeS003G016082P07LogUp_exact q11EdgeS003G016082P07LogY_exact q11EdgeS003G016082P07LogH0_exact q11EdgeS003G016082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P07LogDown = N3.frac (445907327705) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082P07LogUp = N3.frac (891814655411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P07LogY = N3.frac (-103848486183) (995663141593) := rfl
  have hBridge7 : q11EdgeS003G016082P07LogH0 = N3.frac (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348) (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865) := rfl
  have hBridge8 : q11EdgeS003G016082P07LogP6 = N3.frac (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561) (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (445907327705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445907327704 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (995663141593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995663141592 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-103848486183 : Int) * 1 < (0 : Int) * 995663141593 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103848486182 rfl
  have hBridge16 : q11EdgeS003G016082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082P07LogY) = N3.frac (103848486183) (995663141593) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-103848486183) (995663141593))
  have hInt18 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-103848486183 : Int) * (369970719326887004225015924214280731943069806570846687296932466101424409265136109210030087679503299898331773039485049046348 : Int) * (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) = (-38420899134132796118663828828721707722473011550277054816366812824217888642189424420912188605399176971794812437240855029324747604609684 : Int) * 995663141593 * 368625209597886947929144762002959890521452728868270566104719166447243447219069583062977889837425145608993901166730462850865 := rfl
  have hBridge22 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0) = N3.frac (-38420899134132796118663828828721707722473011550277054816366812824217888642189424420912188605399176971794812437240855029324747604609684) (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38420899134132796118663828828721707722473011550277054816366812824217888642189424420912188605399176971794812437240855029324747604609684 : Int) * (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) = (-76841798268265592237327657657443415444946023100554109632733625648435777284378848841824377210798353943589624874481710058649495209219368 : Int) * 1 * 367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) = N3.frac (-76841798268265592237327657657443415444946023100554109632733625648435777284378848841824377210798353943589624874481710058649495209219368) (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (945064813499692698336002500375983951996037244567635024058415034304399461206836092503660826842908833987371521616747603884306858763297011046972363306119350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103848486183 : Int) * (1573265581266248222449757630943556793358508792006518958012143745291658860852494578181248120323863108835329568641612465822175154214561 : Int) * (945064813499692698336002500375983951996037244567635024058415034304399461206836092503660826842908833987371521616747603884306858763297011046972363306119350393 : Int) = (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * 995663141593 * 949181278306282305473410201523420361799502398191649139225057538555542793607742094667206089439094364295633359786527461229878021821819498394621601 := rfl
  have hBridge32 : ((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) = N3.frac (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663) (945064813499692698336002500375983951996037244567635024058415034304399461206836092503660826842908833987371521616747603884306858763297011046972363306119350393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (995663141593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-103848486183 : Int) * (-103848486183 : Int) * (991345091526842366577649 : Int) = (10784508082500741909489 : Int) * 995663141593 * 995663141593 := rfl
  have hBridge37 : (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) = N3.frac (10784508082500741909489) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082P07LogY ^ 2) = (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogY) := pow_two q11EdgeS003G016082P07LogY
  have hBridge39 : (q11EdgeS003G016082P07LogY ^ 2) = N3.frac (10784508082500741909489) (991345091526842366577649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 991345091526842366577649 - (10784508082500741909489 : Int) * 1) * (991345091526842366577649 : Int) = (980560583444341624668160 : Int) * 1 * 991345091526842366577649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2)) = N3.frac (980560583444341624668160) (991345091526842366577649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (945064813499692698336002500375983951996037244567635024058415034304399461206836092503660826842908833987371521616747603884306858763297011046972363306119350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (991345091526842366577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (934783772914746679355443599047340115278321777472732435510503464639187564431738846529147624984041688580596728083787623930215691518020521390358032314133381120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (980560583444341624668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * 991345091526842366577649 * (934783772914746679355443599047340115278321777472732435510503464639187564431738846529147624984041688580596728083787623930215691518020521390358032314133381120 : Int) = (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * 945064813499692698336002500375983951996037244567635024058415034304399461206836092503660826842908833987371521616747603884306858763297011046972363306119350393 * (980560583444341624668160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))) = N3.frac (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663) (934783772914746679355443599047340115278321777472732435510503464639187564431738846529147624984041688580596728083787623930215691518020521390358032314133381120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (934783772914746679355443599047340115278321777472732435510503464639187564431738846529147624984041688580596728083787623930215691518020521390358032314133381120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * (467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 : Int) = (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * 1 * 934783772914746679355443599047340115278321777472732435510503464639187564431738846529147624984041688580596728083787623930215691518020521390358032314133381120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2)))) = N3.frac (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663) (467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G016082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G016082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((891814655411 : Int) * 549755813888 - (445907327705 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G016082P07LogUp - q11EdgeS003G016082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (891814655410 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445907327705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (891814655410 : Int) = (1 : Int) * 1099511627776 * (445907327705 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082P07LogUp - q11EdgeS003G016082P07LogDown) / q11EdgeS003G016082P07LogDown) = N3.frac (1) (891814655410) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76841798268265592237327657657443415444946023100554109632733625648435777284378848841824377210798353943589624874481710058649495209219368 : Int) * 467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 - (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * 367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945) * (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 : Int) = (-1076400550613838750996167480486584151210732826513161868966060517603185789539527387267540896079260749247834599967281387986861145077436404761519802173994230477 : Int) * 367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 * 467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) = N3.frac (-1076400550613838750996167480486584151210732826513161868966060517603185789539527387267540896079260749247834599967281387986861145077436404761519802173994230477) (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1076400550613838750996167480486584151210732826513161868966060517603185789539527387267540896079260749247834599967281387986861145077436404761519802173994230477 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160) * (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 : Int) = (237205934605208188529170889726406084687968205171753317197653488795448601052112509652894938786642533996475067412060101827469801297157760569002775856203216975935047367473347 : Int) * 5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogK : Rat) * L2.lo)) = N3.frac (237205934605208188529170889726406084687968205171753317197653488795448601052112509652894938786642533996475067412060101827469801297157760569002775856203216975935047367473347) (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76841798268265592237327657657443415444946023100554109632733625648435777284378848841824377210798353943589624874481710058649495209219368 : Int) * 467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 + (163381248978317442173321965748740770907966886452173004857051666879130706516389802803337758693147419543069147931329842235774716237456732225910663 : Int) * 367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945) * (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 : Int) = (-1076400550610244363518644496758771067964260529553186597464112711496330652868186511724180320417587318556585356737333866732371888548249361004295754065024195891 : Int) * 367026534258610214829582679301547339761360966987225115304557265887862687153021900370953229365428588503026336831643800734347224937527945 * 467391886457373339677721799523670057639160888736366217755251732319593782215869423264573812492020844290298364041893811965107845759010260695179016157066690560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) = N3.frac (-1076400550610244363518644496758771067964260529553186597464112711496330652868186511724180320417587318556585356737333866732371888548249361004295754065024195891) (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (891814655410 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1028262150206221347290987958952074126806153955220005679061553811103106320874912731182062387482445857438656400892166386323237260669822573529393835545546719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1076400550610244363518644496758771067964260529553186597464112711496330652868186511724180320417587318556585356737333866732371888548249361004295754065024195891 : Int) * 891814655410 + (1 : Int) * 5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160) * (1028262150206221347290987958952074126806153955220005679061553811103106320874912731182062387482445857438656400892166386323237260669822573529393835545546719232 : Int) = (-215280110120895872869101275504180569289544621058361500852247590056049379003901953941884085361019624615750367716367206013011637315903467911019580039529301463 : Int) * 5141310751031106736454939794760370634030769776100028395307769055515531604374563655910311937412229287193282004460831931616186303349112867646969177727733596160 * 891814655410 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogUp - q11EdgeS003G016082P07LogDown) / q11EdgeS003G016082P07LogDown)) = N3.frac (-215280110120895872869101275504180569289544621058361500852247590056049379003901953941884085361019624615750367716367206013011637315903467911019580039529301463) (1028262150206221347290987958952074126806153955220005679061553811103106320874912731182062387482445857438656400892166386323237260669822573529393835545546719232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1028262150206221347290987958952074126806153955220005679061553811103106320874912731182062387482445857438656400892166386323237260669822573529393835545546719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-215280110120895872869101275504180569289544621058361500852247590056049379003901953941884085361019624615750367716367206013011637315903467911019580039529301463 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1028262150206221347290987958952074126806153955220005679061553811103106320874912731182062387482445857438656400892166386323237260669822573529393835545546719232) * (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 : Int) = (237205934606100769196266304242541530425755896384990577571613348366813854778625932295949519558902931890856883639291851095905874648291097316938842319644763991091504236382013 : Int) * 1028262150206221347290987958952074126806153955220005679061553811103106320874912731182062387482445857438656400892166386323237260669822573529393835545546719232 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogUp - q11EdgeS003G016082P07LogDown) / q11EdgeS003G016082P07LogDown)) + ((q11EdgeS003G016082P07LogK : Rat) * L2.hi)) = N3.frac (237205934606100769196266304242541530425755896384990577571613348366813854778625932295949519558902931890856883639291851095905874648291097316938842319644763991091504236382013) (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (531926266024 : Int) * 490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 ≤ (237205934605208188529170889726406084687968205171753317197653488795448601052112509652894938786642533996475067412060101827469801297157760569002775856203216975935047367473347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197986256718365402308089036821169394839820413103453764390539728005443745487200664556424385948690783408513623430177082433568526219670812231997335544076150658283396264886272 rfl
  have hInt115 : (237205934605208188529170889726406084687968205171753317197653488795448601052112509652894938786642533996475067412060101827469801297157760569002775856203216975935047367473347 : Int) * 1099511627776 < ((531926266024 : Int)+1) * 490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292327344873804048113715371706240219153897712821613030511095351904408435410947267106164871998489896598780268901979283115155295739740128667562560708339849341716603735113727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogK : Rat) * L2.lo))) = N3.frac (531926266024) 1099511627776 := root129_rdn_cert (531926266024 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((531926266027 : Int)-1) * 490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 < (237205934606100769196266304242541530425755896384990577571613348366813854778625932295949519558902931890856883639291851095905874648291097316938842319644763991091504236382013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198761875733493678006023579812615805815736633520667854783453331671762643068903126952547105847523108652797575291908539438471184442391576030016496701554185908786994597593087 rfl
  have hInt119 : (237205934606100769196266304242541530425755896384990577571613348366813854778625932295949519558902931890856883639291851095905874648291097316938842319644763991091504236382013 : Int) * 1099511627776 ≤ (531926266027 : Int) * 490313601592169450421804408527409613993718125925066794901635079909852180898147931662589257947180680007293892332156365548723821959410940899559896252416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291551725858675772415780828714793808177981492404398940118181748238089537829244804710042152099657571354496317040247826110252637517019364869543399550861814091213005402406912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogUp - q11EdgeS003G016082P07LogDown) / q11EdgeS003G016082P07LogDown)) + ((q11EdgeS003G016082P07LogK : Rat) * L2.hi))) = N3.frac (531926266027) 1099511627776 := root129_rup_cert (531926266027 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082P07LogPositive.lo = N3.frac (66490783253) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G016082P07LogPositive.hi = N3.frac (531926266027) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (531926266024 : Int) * 137438953472 = (66490783253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogK : Rat) * L2.lo))) = q11EdgeS003G016082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (531926266027 : Int) * 1099511627776 = (531926266027 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082P07LogY * q11EdgeS003G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P07LogY) * q11EdgeS003G016082P07LogP6) / ((1 : Rat) - (q11EdgeS003G016082P07LogY ^ 2))))) + ((q11EdgeS003G016082P07LogUp - q11EdgeS003G016082P07LogDown) / q11EdgeS003G016082P07LogDown)) + ((q11EdgeS003G016082P07LogK : Rat) * L2.hi))) = q11EdgeS003G016082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082P07LogValue : QI := ⟨((66490783253 : Rat) / 137438953472), ((531926266027 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P07LogValue_exact : logI q11EdgeS003G016082P07LogArgument = q11EdgeS003G016082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P07LogArgument q11EdgeS003G016082P07LogK q11EdgeS003G016082P07LogPositive q11EdgeS003G016082P07LogValue q11EdgeS003G016082P07LogK_exact q11EdgeS003G016082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P07LogArgument = N3.frac (159569309854991137917778185645353184089) (98365905156057318689088270819656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98365905156057318689088270819656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98365905156057318689088270819656640624 rfl
  have hInt7 : (0 : Int) * 98365905156057318689088270819656640625 < (159569309854991137917778185645353184089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159569309854991137917778185645353184088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P07LogPositive.lo = N3.frac (66490783253) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G016082P07LogPositive.hi = N3.frac (531926266027) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082P07LogValue.lo = N3.frac (66490783253) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G016082P07LogValue.hi = N3.frac (531926266027) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (66490783253 : Int) * 137438953472 = (66490783253 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G016082P07LogPositive.lo = q11EdgeS003G016082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531926266027 : Int) * 1099511627776 = (531926266027 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082P07LogPositive.hi = q11EdgeS003G016082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P07AtanMagnitude : Rat := ((12319415916256744283 : Rat) / 2793080975781250000)
def q11EdgeS003G016082P07AtanReduced : Rat := ((2793080975781250000 : Rat) / 12319415916256744283)
def q11EdgeS003G016082P07AtanRatio : Rat := ((-1147092013131744283 : Rat) / 52070744640808227132)
def q11EdgeS003G016082P07AtanDown : Rat := ((-24221681777 : Rat) / 1099511627776)
def q11EdgeS003G016082P07AtanUp : Rat := ((-1513855111 : Rat) / 68719476736)
def q11EdgeS003G016082P07AtanIndex : Nat := 1
theorem q11EdgeS003G016082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P07AtanArgument = q11EdgeS003G016082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P07AtanArgument = N3.frac (12319415916256744283) (2793080975781250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2793080975781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2793080975781249999 rfl
  have hInt5 : (0 : Int) * 2793080975781250000 ≤ (12319415916256744283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12319415916256744283 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P07AtanMagnitude = N3.frac (12319415916256744283) (2793080975781250000) := rfl
  have hInt8 : (2793080975781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2793080975781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12319415916256744283 : Int) * 2793080975781250000 = (12319415916256744283 : Int) * 2793080975781250000 := rfl
  have hBridge11 : q11EdgeS003G016082P07AtanArgument = q11EdgeS003G016082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P07AtanMagnitude = q11EdgeS003G016082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P07AtanMagnitude = N3.frac (12319415916256744283) (2793080975781250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2793080975781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2793080975781249999 rfl
  have hInt5 : (1 : Int) * 2793080975781250000 < (12319415916256744283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526334940475494282 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2793080975781250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2793080975781250000 * (12319415916256744283 : Int) = (2793080975781250000 : Int) * 1 * (12319415916256744283 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P07AtanMagnitude) = N3.frac (2793080975781250000) (12319415916256744283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P07AtanReduced = N3.frac (2793080975781250000) (12319415916256744283) := rfl
  have hInt14 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2793080975781250000 : Int) * 12319415916256744283 = (2793080975781250000 : Int) * 12319415916256744283 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P07AtanMagnitude) = q11EdgeS003G016082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P07AtanIndex_exact : atIdx q11EdgeS003G016082P07AtanReduced = q11EdgeS003G016082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P07AtanReduced = N3.frac (2793080975781250000) (12319415916256744283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12319415916256744283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12319415916256744282 rfl
  have hInt12 : (1 : Int) * 12319415916256744283 ≤ (2793080975781250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10025231889993255717 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12319415916256744283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12319415916256744282 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2793080975781250000 : Int) * 8 < (3 : Int) * 12319415916256744283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14613599942520232848 rfl
  have hBridge25 : q11EdgeS003G016082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P07AtanIndex]
theorem q11EdgeS003G016082P07AtanRatio_exact : (q11EdgeS003G016082P07AtanReduced - (q11EdgeS003G016082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P07AtanReduced * ((q11EdgeS003G016082P07AtanIndex : Rat) / 4)) = q11EdgeS003G016082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P07AtanReduced = N3.frac (2793080975781250000) (12319415916256744283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49277663665026977132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2793080975781250000 : Int) * 4 - (1 : Int) * 12319415916256744283) * (49277663665026977132 : Int) = (-1147092013131744283 : Int) * 12319415916256744283 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P07AtanReduced - ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1147092013131744283) (49277663665026977132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2793080975781250000 : Int) * (1 : Int) * (12319415916256744283 : Int) = (698270243945312500 : Int) * 12319415916256744283 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P07AtanReduced * ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (698270243945312500) (12319415916256744283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12319415916256744283 + (698270243945312500 : Int) * 1) * (12319415916256744283 : Int) = (13017686160202056783 : Int) * 1 * 12319415916256744283 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P07AtanReduced * ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13017686160202056783) (12319415916256744283) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49277663665026977132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12319415916256744283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52070744640808227132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13017686160202056783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1147092013131744283 : Int) * 12319415916256744283 * (52070744640808227132 : Int) = (-1147092013131744283 : Int) * 49277663665026977132 * (13017686160202056783 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P07AtanReduced - ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P07AtanReduced * ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1147092013131744283) (52070744640808227132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P07AtanRatio = N3.frac (-1147092013131744283) (52070744640808227132) := rfl
  have hInt35 : (52070744640808227132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (52070744640808227132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1147092013131744283 : Int) * 52070744640808227132 = (-1147092013131744283 : Int) * 52070744640808227132 := rfl
  have hBridge38 : ((q11EdgeS003G016082P07AtanReduced - ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P07AtanReduced * ((q11EdgeS003G016082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P07AtanDown_exact : rdn q11EdgeS003G016082P07AtanRatio = q11EdgeS003G016082P07AtanDown := by
  have hBridge1 : q11EdgeS003G016082P07AtanRatio = N3.frac (-1147092013131744283) (52070744640808227132) := rfl
  have hInt2 : 0 < (52070744640808227132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-24221681777 : Int) * 52070744640808227132 ≤ (-1147092013131744283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13752121535329368956 rfl
  have hInt4 : (-1147092013131744283 : Int) * 1099511627776 < ((-24221681777 : Int)+1) * 52070744640808227132 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38318623105478858175 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P07AtanRatio) = N3.frac (-24221681777) 1099511627776 := root129_rdn_cert (-24221681777 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24221681777 : Int) * 1099511627776 = (-24221681777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P07AtanRatio) = q11EdgeS003G016082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P07AtanUp_exact : rup q11EdgeS003G016082P07AtanRatio = q11EdgeS003G016082P07AtanUp := by
  have hBridge1 : q11EdgeS003G016082P07AtanRatio = N3.frac (-1147092013131744283) (52070744640808227132) := rfl
  have hInt2 : 0 < (52070744640808227132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-24221681776 : Int)-1) * 52070744640808227132 < (-1147092013131744283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13752121535329368955 rfl
  have hInt4 : (-1147092013131744283 : Int) * 1099511627776 ≤ (-24221681776 : Int) * 52070744640808227132 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38318623105478858176 rfl
  have hBridge5 : (rup q11EdgeS003G016082P07AtanRatio) = N3.frac (-24221681776) 1099511627776 := root129_rup_cert (-24221681776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P07AtanUp = N3.frac (-1513855111) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24221681776 : Int) * 68719476736 = (-1513855111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P07AtanRatio) = q11EdgeS003G016082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P07AtanH0 : Rat := ((8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G016082P07AtanH1 : Rat := ((2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G016082P07AtanH2 : Rat := ((1224000739172952226571271769641830044775286188661893424822227779108362653413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G016082P07AtanH3 : Rat := ((144634070411890656952144719961290808848518303311999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082P07AtanH4 : Rat := ((13292903806947964636868375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P07AtanP1 : Rat := ((586689868106253877729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082P07AtanP2 : Rat := ((344205001338533571009920186076449282197441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082P07AtanP3 : Rat := ((201941586836817200215313528049977265778527380504864712450691489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082P07AtanP4 : Rat := ((118477082946459897410611276017457495545427042302046235787396699636555969413706948481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082P07AtanP5 : Rat := ((69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082P07AtanP6 : Rat := ((40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082P07AtanH6_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 6 0 = q11EdgeS003G016082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P07AtanH5_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 5 1 = q11EdgeS003G016082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-586689868106253877729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH6)) = q11EdgeS003G016082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P07AtanDown ^ 2) 5 0 q11EdgeS003G016082P07AtanH6 q11EdgeS003G016082P07AtanH5 q11EdgeS003G016082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a9fd52a7f9080fc : q11EdgeS003G016082P07AtanH4 = N3.frac (13292903806947964636868375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanH4_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 4 2 = q11EdgeS003G016082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH4 = N3.frac (13292903806947964636868375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a9fd52a7f9080fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-586689868106253877729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-586689868106253877729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH5) = N3.frac (-586689868106253877729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-586689868106253877729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292903806947964636868375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH5)) = N3.frac (13292903806947964636868375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292903806947964636868375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292903806947964636868375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH5)) = q11EdgeS003G016082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P07AtanDown ^ 2) 4 1 q11EdgeS003G016082P07AtanH5 q11EdgeS003G016082P07AtanH4 q11EdgeS003G016082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8567335a15a009b2 : q11EdgeS003G016082P07AtanH3 = N3.frac (144634070411890656952144719961290808848518303311999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanH3_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 3 3 = q11EdgeS003G016082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH3 = N3.frac (144634070411890656952144719961290808848518303311999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8567335a15a009b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P07AtanH4 = N3.frac (13292903806947964636868375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a9fd52a7f9080fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-586689868106253877729 : Int) * (13292903806947964636868375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7798811981247421431439782517315728202716920375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH4) = N3.frac (-7798811981247421431439782517315728202716920375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7798811981247421431439782517315728202716920375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144634070411890656952144719961290808848518303311999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH4)) = N3.frac (144634070411890656952144719961290808848518303311999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144634070411890656952144719961290808848518303311999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144634070411890656952144719961290808848518303311999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH4)) = q11EdgeS003G016082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P07AtanDown ^ 2) 3 2 q11EdgeS003G016082P07AtanH4 q11EdgeS003G016082P07AtanH3 q11EdgeS003G016082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eccff7b7185402ac : q11EdgeS003G016082P07AtanH2 = N3.frac (1224000739172952226571271769641830044775286188661893424822227779108362653413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanH2_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 2 4 = q11EdgeS003G016082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH2 = N3.frac (1224000739172952226571271769641830044775286188661893424822227779108362653413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eccff7b7185402ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P07AtanH3 = N3.frac (144634070411890656952144719961290808848518303311999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8567335a15a009b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-586689868106253877729 : Int) * (144634070411890656952144719961290808848518303311999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-84855343693622765990679674602497338632030374582102631209063677484570271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH3) = N3.frac (-84855343693622765990679674602497338632030374582102631209063677484570271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-84855343693622765990679674602497338632030374582102631209063677484570271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224000739172952226571271769641830044775286188661893424822227779108362653413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH3)) = N3.frac (1224000739172952226571271769641830044775286188661893424822227779108362653413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224000739172952226571271769641830044775286188661893424822227779108362653413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224000739172952226571271769641830044775286188661893424822227779108362653413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH3)) = q11EdgeS003G016082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P07AtanDown ^ 2) 2 3 q11EdgeS003G016082P07AtanH3 q11EdgeS003G016082P07AtanH2 q11EdgeS003G016082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8662aa33ca8e85b4 : q11EdgeS003G016082P07AtanH1 = N3.frac (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanH1_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 1 5 = q11EdgeS003G016082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH1 = N3.frac (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8662aa33ca8e85b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P07AtanH2 = N3.frac (1224000739172952226571271769641830044775286188661893424822227779108362653413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eccff7b7185402ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-586689868106253877729 : Int) * (1224000739172952226571271769641830044775286188661893424822227779108362653413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-718108832227336595857694013589353891763199207389621204010083989273708486829769905501134906539077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH2) = N3.frac (-718108832227336595857694013589353891763199207389621204010083989273708486829769905501134906539077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-718108832227336595857694013589353891763199207389621204010083989273708486829769905501134906539077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH2)) = N3.frac (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH2)) = q11EdgeS003G016082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P07AtanDown ^ 2) 1 4 q11EdgeS003G016082P07AtanH2 q11EdgeS003G016082P07AtanH1 q11EdgeS003G016082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23d4937e7441ba91 : q11EdgeS003G016082P07AtanH0 = N3.frac (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanH0_exact : hsum (-q11EdgeS003G016082P07AtanDown ^ 2) 0 6 = q11EdgeS003G016082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge8 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (-586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P07AtanH0 = N3.frac (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23d4937e7441ba91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P07AtanH1 = N3.frac (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8662aa33ca8e85b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-586689868106253877729 : Int) * (2466346917656423808570392376612243338474360524114544328084822973045390074789810065371020075505206203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1446980747824113077428182458730086305307512920207822293254964631886242701905518934771421783184565324673585731796494352987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH1) = N3.frac (-1446980747824113077428182458730086305307512920207822293254964631886242701905518934771421783184565324673585731796494352987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1446980747824113077428182458730086305307512920207822293254964631886242701905518934771421783184565324673585731796494352987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH1)) = N3.frac (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P07AtanDown ^ 2)) * q11EdgeS003G016082P07AtanH1)) = q11EdgeS003G016082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P07AtanDown ^ 2) 0 5 q11EdgeS003G016082P07AtanH1 q11EdgeS003G016082P07AtanH0 q11EdgeS003G016082P07AtanH1_exact hBridge33
theorem q11EdgeS003G016082P07AtanP0_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_020ab150bc1aca20 : q11EdgeS003G016082P07AtanP1 = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanP1_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP1 = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_020ab150bc1aca20
  have hBridge2 : q11EdgeS003G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge10 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (586689868106253877729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07AtanP0 * (q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (586689868106253877729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (586689868106253877729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P07AtanP0 * (q11EdgeS003G016082P07AtanDown ^ 2)) = q11EdgeS003G016082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07AtanDown ^ 2) 0 q11EdgeS003G016082P07AtanP0 q11EdgeS003G016082P07AtanP1 q11EdgeS003G016082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba53df9783d22532 : q11EdgeS003G016082P07AtanP2 = N3.frac (344205001338533571009920186076449282197441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanP2_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP2 = N3.frac (344205001338533571009920186076449282197441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba53df9783d22532
  have hBridge2 : q11EdgeS003G016082P07AtanP1 = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_020ab150bc1aca20
  have hBridge3 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge10 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (586689868106253877729 : Int) * (586689868106253877729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (344205001338533571009920186076449282197441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07AtanP1 * (q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (344205001338533571009920186076449282197441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344205001338533571009920186076449282197441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (344205001338533571009920186076449282197441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P07AtanP1 * (q11EdgeS003G016082P07AtanDown ^ 2)) = q11EdgeS003G016082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07AtanDown ^ 2) 1 q11EdgeS003G016082P07AtanP1 q11EdgeS003G016082P07AtanP2 q11EdgeS003G016082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f946490772607964 : q11EdgeS003G016082P07AtanP3 = N3.frac (201941586836817200215313528049977265778527380504864712450691489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanP3_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP3 = N3.frac (201941586836817200215313528049977265778527380504864712450691489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f946490772607964
  have hBridge2 : q11EdgeS003G016082P07AtanP2 = N3.frac (344205001338533571009920186076449282197441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba53df9783d22532
  have hBridge3 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge10 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (344205001338533571009920186076449282197441 : Int) * (586689868106253877729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (201941586836817200215313528049977265778527380504864712450691489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07AtanP2 * (q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (201941586836817200215313528049977265778527380504864712450691489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201941586836817200215313528049977265778527380504864712450691489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (201941586836817200215313528049977265778527380504864712450691489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P07AtanP2 * (q11EdgeS003G016082P07AtanDown ^ 2)) = q11EdgeS003G016082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07AtanDown ^ 2) 2 q11EdgeS003G016082P07AtanP2 q11EdgeS003G016082P07AtanP3 q11EdgeS003G016082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f038899b213b5749 : q11EdgeS003G016082P07AtanP4 = N3.frac (118477082946459897410611276017457495545427042302046235787396699636555969413706948481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanP4_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP4 = N3.frac (118477082946459897410611276017457495545427042302046235787396699636555969413706948481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f038899b213b5749
  have hBridge2 : q11EdgeS003G016082P07AtanP3 = N3.frac (201941586836817200215313528049977265778527380504864712450691489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f946490772607964
  have hBridge3 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge10 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (201941586836817200215313528049977265778527380504864712450691489 : Int) * (586689868106253877729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (118477082946459897410611276017457495545427042302046235787396699636555969413706948481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07AtanP3 * (q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (118477082946459897410611276017457495545427042302046235787396699636555969413706948481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118477082946459897410611276017457495545427042302046235787396699636555969413706948481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (118477082946459897410611276017457495545427042302046235787396699636555969413706948481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P07AtanP3 * (q11EdgeS003G016082P07AtanDown ^ 2)) = q11EdgeS003G016082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07AtanDown ^ 2) 3 q11EdgeS003G016082P07AtanP3 q11EdgeS003G016082P07AtanP4 q11EdgeS003G016082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38c6401d56c09cce : q11EdgeS003G016082P07AtanP5 = N3.frac (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanP5_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP5 = N3.frac (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38c6401d56c09cce
  have hBridge2 : q11EdgeS003G016082P07AtanP4 = N3.frac (118477082946459897410611276017457495545427042302046235787396699636555969413706948481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f038899b213b5749
  have hBridge3 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge10 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118477082946459897410611276017457495545427042302046235787396699636555969413706948481 : Int) * (586689868106253877729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07AtanP4 * (q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P07AtanP4 * (q11EdgeS003G016082P07AtanDown ^ 2)) = q11EdgeS003G016082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07AtanDown ^ 2) 4 q11EdgeS003G016082P07AtanP4 q11EdgeS003G016082P07AtanP5 q11EdgeS003G016082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea0eb5db4f847cf3 : q11EdgeS003G016082P07AtanP6 = N3.frac (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanP6_exact : (q11EdgeS003G016082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P07AtanP6 = N3.frac (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea0eb5db4f847cf3
  have hBridge2 : q11EdgeS003G016082P07AtanP5 = N3.frac (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38c6401d56c09cce
  have hBridge3 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24221681777 : Int) * (-24221681777 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (586689868106253877729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P07AtanDown ^ 2) = (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanDown) := pow_two q11EdgeS003G016082P07AtanDown
  have hBridge10 : (q11EdgeS003G016082P07AtanDown ^ 2) = N3.frac (586689868106253877729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69509304167472257764206812318862677986264778252956289321856377197265422632340523707749772428537876279649 : Int) * (586689868106253877729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P07AtanP5 * (q11EdgeS003G016082P07AtanDown ^ 2)) = N3.frac (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P07AtanP5 * (q11EdgeS003G016082P07AtanDown ^ 2)) = q11EdgeS003G016082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P07AtanDown ^ 2) 5 q11EdgeS003G016082P07AtanP5 q11EdgeS003G016082P07AtanP6 q11EdgeS003G016082P07AtanP5_exact hBridge19
def q11EdgeS003G016082P07AtanSeries : QI := ⟨((-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833 : Rat) / (45045 * 2 ^ 520)), ((-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G016082P07AtanShifted : QI := ⟨((3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G016082P07AtanPositive : QI := ⟨((19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G016082P07AtanValue : QI := ⟨((1481969702181 : Rat) / 1099511627776), ((1481969702183 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7ba4f23125790f56 : q11EdgeS003G016082P07AtanSeries.lo = N3.frac (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35ded9edeb884669 : q11EdgeS003G016082P07AtanSeries.hi = N3.frac (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanSeries_exact : atser q11EdgeS003G016082P07AtanRatio = q11EdgeS003G016082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P07AtanRatio q11EdgeS003G016082P07AtanDown q11EdgeS003G016082P07AtanUp q11EdgeS003G016082P07AtanH0 q11EdgeS003G016082P07AtanP6 q11EdgeS003G016082P07AtanSeries
    q11EdgeS003G016082P07AtanDown_exact q11EdgeS003G016082P07AtanUp_exact q11EdgeS003G016082P07AtanH0_exact q11EdgeS003G016082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P07AtanDown = N3.frac (-24221681777) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P07AtanUp = N3.frac (-1513855111) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G016082P07AtanH0 = N3.frac (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23d4937e7441ba91
  have hBridge7 : q11EdgeS003G016082P07AtanP6 = N3.frac (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea0eb5db4f847cf3
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24221681777 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24221681776 rfl
  have hBridge11 : q11EdgeS003G016082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-24221681777 : Int) * (8946048846823314150080331748531706058247123059233051649664979705781457767586449220456949727332493020600730905153773570194853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-216688348329252132687747014599524971137764841166501698738790027094601557153643798355277954823534565017064409358243872667972901249293781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanH0) = N3.frac (-216688348329252132687747014599524971137764841166501698738790027094601557153643798355277954823534565017064409358243872667972901249293781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P07AtanDown) = N3.frac (24221681777) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24221681777) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24221681777 : Int) * (40780404494171781907382937259531920006685474513370273681918643251207936595149218314686803890263996116857041792795154257037121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) = N3.frac (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) / (13 : Rat)) = N3.frac (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-216688348329252132687747014599524971137764841166501698738790027094601557153643798355277954823534565017064409358243872667972901249293781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanH0) - (((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) / (13 : Rat))) = N3.frac (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-216688348329252132687747014599524971137764841166501698738790027094601557153643798355277954823534565017064409358243872667972901249293781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (987769980395169552533675593179938626375755276191098700894831495634347311064497247848644009251180142462874971706673797761580007738244017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3405481808363458159294667561059656533411496530345626349482161695968044932864805894137853260439248276573184565547680961559452362075727883529568103029033312670023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanH0) + (((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) / (13 : Rat))) = N3.frac (-3405481808363458159294667561059656533411496530345626349482161695968044932864805894137853260439248276573184565547680961559452362075727883529568103029033312670023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1513855111 : Int) * 1099511627776 - (-24221681777 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G016082P07AtanUp - q11EdgeS003G016082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3405481808363458159294667561059656533411496530345626349482161695968044932864805894137853260439248276573184565547680961559452362075727883529568103029033312670023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanH0) + (((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P07AtanUp - q11EdgeS003G016082P07AtanDown)) = N3.frac (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P07AtanSeries.lo = N3.frac (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba4f23125790f56
  have hBridge53 : q11EdgeS003G016082P07AtanSeries.hi = N3.frac (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ded9edeb884669
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanH0) - (((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) / (13 : Rat))) = q11EdgeS003G016082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P07AtanDown * q11EdgeS003G016082P07AtanH0) + (((-q11EdgeS003G016082P07AtanDown) * q11EdgeS003G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P07AtanUp - q11EdgeS003G016082P07AtanDown)) = q11EdgeS003G016082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d969b512f8a24159 : q11EdgeS003G016082P07AtanShifted.lo = N3.frac (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79c56ca0961e02d1 : q11EdgeS003G016082P07AtanShifted.hi = N3.frac (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanShifted_exact : atanS q11EdgeS003G016082P07AtanReduced = q11EdgeS003G016082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P07AtanReduced q11EdgeS003G016082P07AtanRatio q11EdgeS003G016082P07AtanIndex q11EdgeS003G016082P07AtanSeries q11EdgeS003G016082P07AtanShifted
    q11EdgeS003G016082P07AtanIndex_exact q11EdgeS003G016082P07AtanRatio_exact q11EdgeS003G016082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P07AtanSeries.lo = N3.frac (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba4f23125790f56
  have hBridge9 : q11EdgeS003G016082P07AtanSeries.hi = N3.frac (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ded9edeb884669
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3405481808363458159301512807023795058410554902206363324162945680032049246862007076402599287304925242500775668531791639946720085629655132948055852482659343707833 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P07AtanSeries.lo) = N3.frac (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3405481808222838995845683690997072486195463354103180746145818070477594207618481024162716918080929088160689569706786557447088600747402429465094562217411471692103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P07AtanSeries.hi) = N3.frac (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P07AtanShifted.lo = N3.frac (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d969b512f8a24159
  have hBridge21 : q11EdgeS003G016082P07AtanShifted.hi = N3.frac (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c56ca0961e02d1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P07AtanSeries.lo) = q11EdgeS003G016082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P07AtanSeries.hi) = q11EdgeS003G016082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_187ef0186acb3a4f : q11EdgeS003G016082P07AtanPositive.lo = N3.frac (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6b8bd3750f20296 : q11EdgeS003G016082P07AtanPositive.hi = N3.frac (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P07AtanPositive_exact : atanP q11EdgeS003G016082P07AtanMagnitude = q11EdgeS003G016082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P07AtanMagnitude q11EdgeS003G016082P07AtanReduced q11EdgeS003G016082P07AtanShifted q11EdgeS003G016082P07AtanPositive
    q11EdgeS003G016082P07AtanReduced_exact q11EdgeS003G016082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P07AtanMagnitude = N3.frac (12319415916256744283) (2793080975781250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2793080975781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2793080975781249999 rfl
  have hInt7 : (1 : Int) * 2793080975781250000 < (12319415916256744283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526334940475494282 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P07AtanShifted.lo = N3.frac (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d969b512f8a24159
  have hBridge24 : q11EdgeS003G016082P07AtanShifted.hi = N3.frac (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c56ca0961e02d1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3287435392863416361254036567735578702535055191005413977267206097152323487493469609343961472882759363783349923923023937217819894931961133778125657160523772429286397820330973033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P07AtanShifted.hi) = N3.frac (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3287435392850005872766310935389682373911621956828987668111834495794919710236532614909710148999689031140990495723389356326345762658393747271735710202487816214737581415571253399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P07AtanShifted.lo) = N3.frac (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P07AtanPositive.lo = N3.frac (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_187ef0186acb3a4f
  have hBridge46 : q11EdgeS003G016082P07AtanPositive.hi = N3.frac (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6b8bd3750f20296
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P07AtanShifted.hi) = q11EdgeS003G016082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P07AtanShifted.lo) = q11EdgeS003G016082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P07AtanValue_exact : atanI q11EdgeS003G016082P07AtanArgument = q11EdgeS003G016082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P07AtanArgument q11EdgeS003G016082P07AtanMagnitude q11EdgeS003G016082P07AtanPositive q11EdgeS003G016082P07AtanValue
    q11EdgeS003G016082P07AtanMagnitude_exact q11EdgeS003G016082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P07AtanArgument = N3.frac (12319415916256744283) (2793080975781250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2793080975781250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2793080975781249999 rfl
  have hInt7 : (0 : Int) * 2793080975781250000 ≤ (12319415916256744283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12319415916256744283 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P07AtanPositive.lo = N3.frac (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_187ef0186acb3a4f
  have hBridge10 : q11EdgeS003G016082P07AtanPositive.hi = N3.frac (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6b8bd3750f20296
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1481969702181 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12421100001531973316172098946286870952556459805319055456672321017521021948236724579138305036850128342847381584891329899169619845516347005143979169714462326472957197164899991552 rfl
  have hInt13 : (19873937585597080568718932060129819754394377622926512580620576229520293666691232043264644474817127987703326902074829157192409320527770961628978114818091171714198521911815039127 : Int) * 1099511627776 < ((1481969702181 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2323887991736197737302314043073049428603404291081929887555164950068012737668131953333385094031906933038787483761264440691399286594593747864739182811881865527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P07AtanPositive.lo) = N3.frac (1481969702181) 1099511627776 := root129_rdn_cert (1481969702181 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1481969702183 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12421100115735749629492388140900530049861302787966713892651567226207124107928682905763129885670970298221933104730278903410593077802321195155570890379905779613317128443444330495 rfl
  have hInt17 : (19873937585610491057280382632442056938285182922049738491681747151359702370669306467536840972129722603008044780928873914463314298144601319834673157436681831693790930079206479721 : Int) * 1099511627776 ≤ (1481969702183 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2323887877532421423982024848459390331298561308434271451575918741381910577976173626708560245211064977664235963922315436450426054308619557853147462146438412386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G016082P07AtanPositive.hi) = N3.frac (1481969702183) 1099511627776 := root129_rup_cert (1481969702183 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P07AtanValue.lo = N3.frac (1481969702181) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082P07AtanValue.hi = N3.frac (1481969702183) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1481969702181 : Int) * 1099511627776 = (1481969702181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P07AtanPositive.lo) = q11EdgeS003G016082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1481969702183 : Int) * 1099511627776 = (1481969702183 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P07AtanPositive.hi) = q11EdgeS003G016082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P07 : EV := ⟨⟨((-618027296247 : Rat) / 1099511627776), ((-154506824061 : Rat) / 274877906944)⟩, ⟨((66490783253 : Rat) / 274877906944), ((531926266027 : Rat) / 2199023255552)⟩, ⟨((1481969702181 : Rat) / 1099511627776), ((1481969702183 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082P07AtU_exact : edge q11EdgeS003G016082P07U q11EdgeS003G016082Y = q11EdgeS003G016082P07 := by
  refine q11Edge082_exact q11EdgeS003G016082P07U q11EdgeS003G016082Y q11EdgeS003G016082P07LogArgument q11EdgeS003G016082P07AtanArgument q11EdgeS003G016082P07LogValue q11EdgeS003G016082P07AtanValue q11EdgeS003G016082P07
    q11EdgeS003G016082P07LogArgument_exact q11EdgeS003G016082P07AtanArgument_exact q11EdgeS003G016082P07LogValue_exact q11EdgeS003G016082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P07U = N3.frac (12319415916256744283) (9917958719215225625) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (9917958719215225625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9917958719215225624 rfl
  have hInt18 : (0 : Int) * 9917958719215225625 ≤ (12319415916256744283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12319415916256744283 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P07LogValue.lo = N3.frac (66490783253) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G016082P07LogValue.hi = N3.frac (531926266027) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (66490783253 : Int) * (274877906944 : Int) = (66490783253 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) = N3.frac (66490783253) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (531926266027 : Int) * (2199023255552 : Int) = (531926266027 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) = N3.frac (531926266027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P07AtanValue.lo = N3.frac (1481969702181) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082P07AtanValue.hi = N3.frac (1481969702183) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((66490783253 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-208387123691 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) - (1 : Rat)) = N3.frac (-208387123691) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2726227733894876214056714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12319415916256744283 : Int) * (-208387123691 : Int) * (2726227733894876214056714240000 : Int) = (-2567207648341868268614478108553 : Int) * 9917958719215225625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2567207648341868268614478108553) (2726227733894876214056714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1481969702181 : Int) * (1090491093557950485622685696 : Int) = (413926138184595593630390625 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.lo) = N3.frac (413926138184595593630390625) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2726227733894876214056714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2726227733894876214056714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2567207648341868268614478108553 : Int) * 1090491093557950485622685696 + (413926138184595593630390625 : Int) * 2726227733894876214056714240000) * (2726227733894876214056714240000 : Int) = (-1532392302880379284538501546053 : Int) * 2726227733894876214056714240000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.lo)) = N3.frac (-1532392302880379284538501546053) (2726227733894876214056714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((531926266027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1667096989525 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1667096989525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9917958719215225625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (872392874846360388498148556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12319415916256744283 : Int) * (-1667096989525 : Int) * (872392874846360388498148556800 : Int) = (-821506447467919516046682185423 : Int) * 9917958719215225625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) - (1 : Rat))) = N3.frac (-821506447467919516046682185423) (872392874846360388498148556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1481969702183 : Int) * (1090491093557950485622685696 : Int) = (413926138185154209825546875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.hi) = N3.frac (413926138185154209825546875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (872392874846360388498148556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872392874846360388498148556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-821506447467919516046682185423 : Int) * 1090491093557950485622685696 + (413926138185154209825546875 : Int) * 872392874846360388498148556800) * (872392874846360388498148556800 : Int) = (-490365536919796148186244685423 : Int) * 872392874846360388498148556800 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.hi)) = N3.frac (-490365536919796148186244685423) (872392874846360388498148556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2726227733894876214056714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-618027296247 : Int) * 2726227733894876214056714240000 ≤ (-1532392302880379284538501546053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1217104545024613419276799311872 rfl
  have hInt80 : (-1532392302880379284538501546053 : Int) * 1099511627776 < ((-618027296247 : Int)+1) * 2726227733894876214056714240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1509123188870262794779914928127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.lo))) = N3.frac (-618027296247) 1099511627776 := root129_rdn_cert (-618027296247 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (872392874846360388498148556800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-618027296244 : Int)-1) * 872392874846360388498148556800 < (-490365536919796148186244685423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761492632025744665381020106751 rfl
  have hInt84 : (-490365536919796148186244685423 : Int) * 1099511627776 ≤ (-618027296244 : Int) * 872392874846360388498148556800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110900242820615723117128450048 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.hi))) = N3.frac (-618027296244) 1099511627776 := root129_rup_cert (-618027296244 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P07.g.lo = N3.frac (-618027296247) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-618027296247 : Int) * 1099511627776 = (-618027296247 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.lo))) = q11EdgeS003G016082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P07.g.hi = N3.frac (-154506824061) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-618027296244 : Int) * 274877906944 = (-154506824061 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P07AtanValue.hi))) = q11EdgeS003G016082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P07.l.lo = N3.frac (66490783253) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (66490783253 : Int) * 274877906944 = (66490783253 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.lo) = q11EdgeS003G016082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P07.l.hi = N3.frac (531926266027) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (531926266027 : Int) * 2199023255552 = (531926266027 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P07LogValue.hi) = q11EdgeS003G016082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P07.a.lo = N3.frac (1481969702181) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1481969702181 : Int) * 1099511627776 = (1481969702181 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082P07AtanValue.lo = q11EdgeS003G016082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P07.a.hi = N3.frac (1481969702183) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1481969702183 : Int) * 1099511627776 = (1481969702183 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082P07AtanValue.hi = q11EdgeS003G016082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P07_exact : edge (q11EdgeS003G016082X - pinnedEdge 7) q11EdgeS003G016082Y = q11EdgeS003G016082P07 := by
  rw [q11EdgeS003G016082P07U_exact]
  exact q11EdgeS003G016082P07AtU_exact

end Li2Lean.P0.Q11Data
end
