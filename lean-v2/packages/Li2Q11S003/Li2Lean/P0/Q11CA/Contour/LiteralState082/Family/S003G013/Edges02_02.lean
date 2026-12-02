/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082P02U : Rat := ((2372146657935631092989 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082P02LogArgument : Rat := ((5736499966539398432839255517713790764954121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082P02AtanArgument : Rat := ((2372146657935631092989 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082P02U_exact : q11EdgeS003G013082X - pinnedEdge 2 = q11EdgeS003G013082P02U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (16 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (2372146657935631092989 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 2) = N3.frac (2372146657935631092989) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P02U = N3.frac (2372146657935631092989) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2372146657935631092989 : Int) * 1266692313233418805000 = (2372146657935631092989 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 2) = q11EdgeS003G013082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P02LogArgument_exact : q11EdgeS003G013082P02U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P02LogArgument := by
  have hBridge1 : q11EdgeS003G013082P02U = N3.frac (2372146657935631092989) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372146657935631092989 : Int) * (2372146657935631092989 : Int) * (1604509416404629581060776268527628025000000 : Int) = (5627079766755183988713630517713790764954121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082P02U * q11EdgeS003G013082P02U) = N3.frac (5627079766755183988713630517713790764954121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02U ^ 2) = (q11EdgeS003G013082P02U * q11EdgeS003G013082P02U) := pow_two q11EdgeS003G013082P02U
  have hBridge8 : (q11EdgeS003G013082P02U ^ 2) = N3.frac (5627079766755183988713630517713790764954121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5627079766755183988713630517713790764954121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (5736499966539398432839255517713790764954121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P02U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (5736499966539398432839255517713790764954121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P02LogArgument = N3.frac (5736499966539398432839255517713790764954121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5736499966539398432839255517713790764954121 : Int) * 1604509416404629581060776268527628025000000 = (5736499966539398432839255517713790764954121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P02U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P02AtanArgument_exact : q11EdgeS003G013082P02U / q11EdgeS003G013082Y = q11EdgeS003G013082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P02U = N3.frac (2372146657935631092989) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2372146657935631092989 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (2372146657935631092989 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P02U / q11EdgeS003G013082Y) = N3.frac (2372146657935631092989) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P02AtanArgument = N3.frac (2372146657935631092989) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2372146657935631092989 : Int) * 330787242475000000000 = (2372146657935631092989 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P02U / q11EdgeS003G013082Y) = q11EdgeS003G013082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P02LogK : Int := 2
def q11EdgeS003G013082P02LogDown : Rat := ((982753412267 : Rat) / 1099511627776)
def q11EdgeS003G013082P02LogUp : Rat := ((245688353067 : Rat) / 274877906944)
def q11EdgeS003G013082P02LogY : Rat := ((-116758215509 : Rat) / 2082265040043)
theorem q11EdgeS003G013082P02LogK_exact : logRed q11EdgeS003G013082P02LogArgument = q11EdgeS003G013082P02LogK := by
  have hBridge1 : q11EdgeS003G013082P02LogArgument = N3.frac (5736499966539398432839255517713790764954121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (557440606035326086228386142153772916652281 : Int) * 5736499966539398432839255517713790764954121 + (-1992981770736414736496398568404186640057675 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P02LogArgument.num = (5736499966539398432839255517713790764954121 : Int) ∧ q11EdgeS003G013082P02LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (557440606035326086228386142153772916652281) (-1992981770736414736496398568404186640057675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5736499966539398432839255517713790764954121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5736499966539398432839255517713790764954121 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5736499966539398432839255517713790764954121 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5736499966539398432839255517713790764954121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (5736499966539398432839255517713790764954121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P02LogArgument / pow2z (2 : Int)) = N3.frac (5736499966539398432839255517713790764954121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6418037665618518324243105074110512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6418037665618518324243105074110512099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5736499966539398432839255517713790764954121 : Int) * 3 ≤ (4 : Int) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8462650762855877998454653743300676105137637 rfl
  have hBridge42 : (q11EdgeS003G013082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6418037665618518324243105074110512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6418037665618518324243105074110512099999999 rfl
  have hInt45 : (2 : Int) * 6418037665618518324243105074110512100000000 ≤ (5736499966539398432839255517713790764954121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4373424568381158650031556404920348094862363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5736499966539398432839255517713790764954121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G013082P02LogDown_exact : rdn (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK) = q11EdgeS003G013082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogArgument = N3.frac (5736499966539398432839255517713790764954121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5736499966539398432839255517713790764954121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (5736499966539398432839255517713790764954121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK) = N3.frac (5736499966539398432839255517713790764954121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6418037665618518324243105074110512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (982753412267 : Int) * 6418037665618518324243105074110512100000000 ≤ (5736499966539398432839255517713790764954121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973474272335026003951999928389863969264896 rfl
  have hInt18 : (5736499966539398432839255517713790764954121 : Int) * 1099511627776 < ((982753412267 : Int)+1) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4444563393283492320291105145720648130735103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK)) = N3.frac (982753412267) 1099511627776 := root129_rdn_cert (982753412267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P02LogDown = N3.frac (982753412267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (982753412267 : Int) * 1099511627776 = (982753412267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK)) = q11EdgeS003G013082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P02LogUp_exact : rup (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK) = q11EdgeS003G013082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogArgument = N3.frac (5736499966539398432839255517713790764954121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5736499966539398432839255517713790764954121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (5736499966539398432839255517713790764954121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK) = N3.frac (5736499966539398432839255517713790764954121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6418037665618518324243105074110512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((982753412268 : Int)-1) * 6418037665618518324243105074110512100000000 < (5736499966539398432839255517713790764954121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973474272335026003951999928389863969264895 rfl
  have hInt18 : (5736499966539398432839255517713790764954121 : Int) * 1099511627776 ≤ (982753412268 : Int) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4444563393283492320291105145720648130735104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK)) = N3.frac (982753412268) 1099511627776 := root129_rup_cert (982753412268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P02LogUp = N3.frac (245688353067) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (982753412268 : Int) * 274877906944 = (245688353067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P02LogArgument / pow2z q11EdgeS003G013082P02LogK)) = q11EdgeS003G013082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P02LogY_exact : logCoordinate q11EdgeS003G013082P02LogDown = q11EdgeS003G013082P02LogY := by
  have hBridge1 : q11EdgeS003G013082P02LogDown = N3.frac (982753412267) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((982753412267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-116758215509 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P02LogDown - (1 : Rat)) = N3.frac (-116758215509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((982753412267 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2082265040043 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P02LogDown + (1 : Rat)) = N3.frac (2082265040043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116758215509 : Int) * 1099511627776 * (2082265040043 : Int) = (-116758215509 : Int) * 1099511627776 * (2082265040043 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P02LogDown - (1 : Rat)) / (q11EdgeS003G013082P02LogDown + (1 : Rat))) = N3.frac (-116758215509) (2082265040043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P02LogDown = ((q11EdgeS003G013082P02LogDown - (1 : Rat)) / (q11EdgeS003G013082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P02LogDown = N3.frac (-116758215509) (2082265040043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt23 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116758215509 : Int) * 2082265040043 = (-116758215509 : Int) * 2082265040043 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P02LogDown = q11EdgeS003G013082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P02LogH0 : Rat := ((590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388 : Rat) / 589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865)
def q11EdgeS003G013082P02LogH1 : Rat := ((45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883 : Rat) / 136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385)
def q11EdgeS003G013082P02LogH2 : Rat := ((6290474561157071280921923617388654881559069353137413070894726350251699473248 : Rat) / 31381722329264904417021701960694379969102687962414445436079979863696307973865)
def q11EdgeS003G013082P02LogH3 : Rat := ((207300423441656181406354970454855034992838260473095 : Rat) / 1447553939981737724041374152589566062489513929487677)
def q11EdgeS003G013082P02LogH4 : Rat := ((5312977443870850569002452 : Rat) / 47694104666838040327860339)
def q11EdgeS003G013082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P02LogP1 : Rat := ((13632480888846088129081 : Rat) / 4335827696985276393441849)
def q11EdgeS003G013082P02LogP2 : Rat := ((185844535184753829043236684130027786917904561 : Rat) / 18799401817944645766771092890773585227136544538801)
def q11EdgeS003G013082P02LogP3 : Rat := ((2533522074202640978491139865953839758399511727206442965357406638441 : Rat) / 81510967088999751732523901196608779140526462240037520613194752892717683049)
def q11EdgeS003G013082P02LogP4 : Rat := ((34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721 : Rat) / 353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601)
def q11EdgeS003G013082P02LogP5 : Rat := ((470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401 : Rat) / 1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249)
def q11EdgeS003G013082P02LogP6 : Rat := ((6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481 : Rat) / 6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401)
theorem q11EdgeS003G013082P02LogH6_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 6 0 = q11EdgeS003G013082P02LogH6 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P02LogH5_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 5 1 = q11EdgeS003G013082P02LogH5 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13632480888846088129081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4335827696985276393441849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH6)) = q11EdgeS003G013082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 5 0 q11EdgeS003G013082P02LogH6 q11EdgeS003G013082P02LogH5 q11EdgeS003G013082P02LogH6_exact hBridge32
theorem q11EdgeS003G013082P02LogH4_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 4 2 = q11EdgeS003G013082P02LogH4 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH4 = N3.frac (5312977443870850569002452) (47694104666838040327860339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47694104666838040327860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13632480888846088129081 : Int) * (1 : Int) * (47694104666838040327860339 : Int) = (13632480888846088129081 : Int) * 4335827696985276393441849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH5) = N3.frac (13632480888846088129081) (47694104666838040327860339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47694104666838040327860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47694104666838040327860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47694104666838040327860339 + (13632480888846088129081 : Int) * 9) * (47694104666838040327860339 : Int) = (5312977443870850569002452 : Int) * 9 * 47694104666838040327860339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH5)) = N3.frac (5312977443870850569002452) (47694104666838040327860339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47694104666838040327860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47694104666838040327860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5312977443870850569002452 : Int) * 47694104666838040327860339 = (5312977443870850569002452 : Int) * 47694104666838040327860339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH5)) = q11EdgeS003G013082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 4 1 q11EdgeS003G013082P02LogH5 q11EdgeS003G013082P02LogH4 q11EdgeS003G013082P02LogH5_exact hBridge32
theorem q11EdgeS003G013082P02LogH3_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 3 3 = q11EdgeS003G013082P02LogH3 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH3 = N3.frac (207300423441656181406354970454855034992838260473095) (1447553939981737724041374152589566062489513929487677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P02LogH4 = N3.frac (5312977443870850569002452) (47694104666838040327860339) := rfl
  have hInt19 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47694104666838040327860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206793419997391103434482021798509437498501989926811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13632480888846088129081 : Int) * (5312977443870850569002452 : Int) * (206793419997391103434482021798509437498501989926811 : Int) = (72429063466439710267564093763656784905181506612 : Int) * 4335827696985276393441849 * 47694104666838040327860339 := rfl
  have hBridge23 : ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH4) = N3.frac (72429063466439710267564093763656784905181506612) (206793419997391103434482021798509437498501989926811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206793419997391103434482021798509437498501989926811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1447553939981737724041374152589566062489513929487677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206793419997391103434482021798509437498501989926811 + (72429063466439710267564093763656784905181506612 : Int) * 7) * (1447553939981737724041374152589566062489513929487677 : Int) = (207300423441656181406354970454855034992838260473095 : Int) * 7 * 206793419997391103434482021798509437498501989926811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH4)) = N3.frac (207300423441656181406354970454855034992838260473095) (1447553939981737724041374152589566062489513929487677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1447553939981737724041374152589566062489513929487677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1447553939981737724041374152589566062489513929487677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207300423441656181406354970454855034992838260473095 : Int) * 1447553939981737724041374152589566062489513929487677 = (207300423441656181406354970454855034992838260473095 : Int) * 1447553939981737724041374152589566062489513929487677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH4)) = q11EdgeS003G013082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 3 2 q11EdgeS003G013082P02LogH4 q11EdgeS003G013082P02LogH3 q11EdgeS003G013082P02LogH4_exact hBridge32
theorem q11EdgeS003G013082P02LogH2_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 2 4 = q11EdgeS003G013082P02LogH2 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH2 = N3.frac (6290474561157071280921923617388654881559069353137413070894726350251699473248) (31381722329264904417021701960694379969102687962414445436079979863696307973865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P02LogH3 = N3.frac (207300423441656181406354970454855034992838260473095) (1447553939981737724041374152589566062489513929487677) := rfl
  have hInt19 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1447553939981737724041374152589566062489513929487677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6276344465852980883404340392138875993820537592482889087215995972739261594773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13632480888846088129081 : Int) * (207300423441656181406354970454855034992838260473095 : Int) * (6276344465852980883404340392138875993820537592482889087215995972739261594773 : Int) = (2826019060818079503516645049955777547706352130904796735746075502487575695 : Int) * 4335827696985276393441849 * 1447553939981737724041374152589566062489513929487677 := rfl
  have hBridge23 : ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH3) = N3.frac (2826019060818079503516645049955777547706352130904796735746075502487575695) (6276344465852980883404340392138875993820537592482889087215995972739261594773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6276344465852980883404340392138875993820537592482889087215995972739261594773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31381722329264904417021701960694379969102687962414445436079979863696307973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6276344465852980883404340392138875993820537592482889087215995972739261594773 + (2826019060818079503516645049955777547706352130904796735746075502487575695 : Int) * 5) * (31381722329264904417021701960694379969102687962414445436079979863696307973865 : Int) = (6290474561157071280921923617388654881559069353137413070894726350251699473248 : Int) * 5 * 6276344465852980883404340392138875993820537592482889087215995972739261594773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH3)) = N3.frac (6290474561157071280921923617388654881559069353137413070894726350251699473248) (31381722329264904417021701960694379969102687962414445436079979863696307973865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31381722329264904417021701960694379969102687962414445436079979863696307973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31381722329264904417021701960694379969102687962414445436079979863696307973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6290474561157071280921923617388654881559069353137413070894726350251699473248 : Int) * 31381722329264904417021701960694379969102687962414445436079979863696307973865 = (6290474561157071280921923617388654881559069353137413070894726350251699473248 : Int) * 31381722329264904417021701960694379969102687962414445436079979863696307973865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH3)) = q11EdgeS003G013082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 2 3 q11EdgeS003G013082P02LogH3 q11EdgeS003G013082P02LogH2 q11EdgeS003G013082P02LogH3_exact hBridge32
theorem q11EdgeS003G013082P02LogH1_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 1 5 = q11EdgeS003G013082P02LogH1 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH1 = N3.frac (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883) (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P02LogH2 = N3.frac (6290474561157071280921923617388654881559069353137413070894726350251699473248) (31381722329264904417021701960694379969102687962414445436079979863696307973865) := rfl
  have hInt19 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31381722329264904417021701960694379969102687962414445436079979863696307973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13632480888846088129081 : Int) * (6290474561157071280921923617388654881559069353137413070894726350251699473248 : Int) * (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) = (85754774236746257255702813688895248663153871287285817164117304752453880890966959204985073530325088 : Int) * 4335827696985276393441849 * 31381722329264904417021701960694379969102687962414445436079979863696307973865 := rfl
  have hBridge23 : ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH2) = N3.frac (85754774236746257255702813688895248663153871287285817164117304752453880890966959204985073530325088) (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 + (85754774236746257255702813688895248663153871287285817164117304752453880890966959204985073530325088 : Int) * 3) * (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) = (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883 : Int) * 3 * 136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH2)) = N3.frac (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883) (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883 : Int) * 136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 = (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883 : Int) * 136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH2)) = q11EdgeS003G013082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 1 4 q11EdgeS003G013082P02LogH2 q11EdgeS003G013082P02LogH1 q11EdgeS003G013082P02LogH2_exact hBridge32
theorem q11EdgeS003G013082P02LogH0_exact : hsum (q11EdgeS003G013082P02LogY ^ 2) 0 6 = q11EdgeS003G013082P02LogH0 := by
  have hBridge1 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt2 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge6 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge8 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P02LogH0 = N3.frac (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388) (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P02LogH1 = N3.frac (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883) (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385) := rfl
  have hInt19 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13632480888846088129081 : Int) * (45441001725679437620151401210086386956627709603434671980303001407418391203268081677785383557160083883 : Int) * (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) = (619473587595347044304948788432508889209002326666557365239441997203089819242550983060196255108375629744799884098180491701523 : Int) * 4335827696985276393441849 * 136065740854328074088687095189192475123893667196442158489416652307997811967131344155741195450889276385 := rfl
  have hBridge23 : ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH1) = N3.frac (619473587595347044304948788432508889209002326666557365239441997203089819242550983060196255108375629744799884098180491701523) (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 + (619473587595347044304948788432508889209002326666557365239441997203089819242550983060196255108375629744799884098180491701523 : Int) * 1) * (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) = (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388 : Int) * 1 * 589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH1)) = N3.frac (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388) (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388 : Int) * 589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 = (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388 : Int) * 589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P02LogY ^ 2) * q11EdgeS003G013082P02LogH1)) = q11EdgeS003G013082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 0 5 q11EdgeS003G013082P02LogH1 q11EdgeS003G013082P02LogH0 q11EdgeS003G013082P02LogH1_exact hBridge32
theorem q11EdgeS003G013082P02LogP0_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P02LogP0 := by
  have hBridge1 : q11EdgeS003G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P02LogP1_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P02LogP1 := by
  have hBridge1 : q11EdgeS003G013082P02LogP1 = N3.frac (13632480888846088129081) (4335827696985276393441849) := rfl
  have hBridge2 : q11EdgeS003G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt4 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge8 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge10 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13632480888846088129081 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 1 * 4335827696985276393441849 := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogP0 * (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13632480888846088129081 : Int) * 4335827696985276393441849 = (13632480888846088129081 : Int) * 4335827696985276393441849 := rfl
  have hBridge19 : (q11EdgeS003G013082P02LogP0 * (q11EdgeS003G013082P02LogY ^ 2)) = q11EdgeS003G013082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 0 q11EdgeS003G013082P02LogP0 q11EdgeS003G013082P02LogP1 q11EdgeS003G013082P02LogP0_exact hBridge19
theorem q11EdgeS003G013082P02LogP2_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P02LogP2 := by
  have hBridge1 : q11EdgeS003G013082P02LogP2 = N3.frac (185844535184753829043236684130027786917904561) (18799401817944645766771092890773585227136544538801) := rfl
  have hBridge2 : q11EdgeS003G013082P02LogP1 = N3.frac (13632480888846088129081) (4335827696985276393441849) := rfl
  have hBridge3 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt4 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge8 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge10 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge9.trans hBridge8
  have hInt11 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18799401817944645766771092890773585227136544538801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13632480888846088129081 : Int) * (13632480888846088129081 : Int) * (18799401817944645766771092890773585227136544538801 : Int) = (185844535184753829043236684130027786917904561 : Int) * 4335827696985276393441849 * 4335827696985276393441849 := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogP1 * (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (185844535184753829043236684130027786917904561) (18799401817944645766771092890773585227136544538801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18799401817944645766771092890773585227136544538801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18799401817944645766771092890773585227136544538801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185844535184753829043236684130027786917904561 : Int) * 18799401817944645766771092890773585227136544538801 = (185844535184753829043236684130027786917904561 : Int) * 18799401817944645766771092890773585227136544538801 := rfl
  have hBridge19 : (q11EdgeS003G013082P02LogP1 * (q11EdgeS003G013082P02LogY ^ 2)) = q11EdgeS003G013082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 1 q11EdgeS003G013082P02LogP1 q11EdgeS003G013082P02LogP2 q11EdgeS003G013082P02LogP1_exact hBridge19
theorem q11EdgeS003G013082P02LogP3_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P02LogP3 := by
  have hBridge1 : q11EdgeS003G013082P02LogP3 = N3.frac (2533522074202640978491139865953839758399511727206442965357406638441) (81510967088999751732523901196608779140526462240037520613194752892717683049) := rfl
  have hBridge2 : q11EdgeS003G013082P02LogP2 = N3.frac (185844535184753829043236684130027786917904561) (18799401817944645766771092890773585227136544538801) := rfl
  have hBridge3 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt4 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge8 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge10 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge9.trans hBridge8
  have hInt11 : (18799401817944645766771092890773585227136544538801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81510967088999751732523901196608779140526462240037520613194752892717683049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185844535184753829043236684130027786917904561 : Int) * (13632480888846088129081 : Int) * (81510967088999751732523901196608779140526462240037520613194752892717683049 : Int) = (2533522074202640978491139865953839758399511727206442965357406638441 : Int) * 18799401817944645766771092890773585227136544538801 * 4335827696985276393441849 := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogP2 * (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (2533522074202640978491139865953839758399511727206442965357406638441) (81510967088999751732523901196608779140526462240037520613194752892717683049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81510967088999751732523901196608779140526462240037520613194752892717683049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81510967088999751732523901196608779140526462240037520613194752892717683049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2533522074202640978491139865953839758399511727206442965357406638441 : Int) * 81510967088999751732523901196608779140526462240037520613194752892717683049 = (2533522074202640978491139865953839758399511727206442965357406638441 : Int) * 81510967088999751732523901196608779140526462240037520613194752892717683049 := rfl
  have hBridge19 : (q11EdgeS003G013082P02LogP2 * (q11EdgeS003G013082P02LogY ^ 2)) = q11EdgeS003G013082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 2 q11EdgeS003G013082P02LogP2 q11EdgeS003G013082P02LogP3 q11EdgeS003G013082P02LogP2_exact hBridge19
theorem q11EdgeS003G013082P02LogP4_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P02LogP4 := by
  have hBridge1 : q11EdgeS003G013082P02LogP4 = N3.frac (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721) (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601) := rfl
  have hBridge2 : q11EdgeS003G013082P02LogP3 = N3.frac (2533522074202640978491139865953839758399511727206442965357406638441) (81510967088999751732523901196608779140526462240037520613194752892717683049) := rfl
  have hBridge3 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt4 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge8 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge10 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge9.trans hBridge8
  have hInt11 : (81510967088999751732523901196608779140526462240037520613194752892717683049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2533522074202640978491139865953839758399511727206442965357406638441 : Int) * (13632480888846088129081 : Int) * (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 : Int) = (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721 : Int) * 81510967088999751732523901196608779140526462240037520613194752892717683049 * 4335827696985276393441849 := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogP3 * (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721) (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721 : Int) * 353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 = (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721 : Int) * 353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 := rfl
  have hBridge19 : (q11EdgeS003G013082P02LogP3 * (q11EdgeS003G013082P02LogY ^ 2)) = q11EdgeS003G013082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 3 q11EdgeS003G013082P02LogP3 q11EdgeS003G013082P02LogP4 q11EdgeS003G013082P02LogP3_exact hBridge19
theorem q11EdgeS003G013082P02LogP5_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P02LogP5 := by
  have hBridge1 : q11EdgeS003G013082P02LogP5 = N3.frac (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401) (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249) := rfl
  have hBridge2 : q11EdgeS003G013082P02LogP4 = N3.frac (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721) (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601) := rfl
  have hBridge3 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt4 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge8 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge10 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge9.trans hBridge8
  have hInt11 : (353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34538191258037203930153610260311314088115858500366019287912910262999440494812675104602721 : Int) * (13632480888846088129081 : Int) * (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 : Int) = (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401 : Int) * 353417508712540452178408039452447987334788745964784827245238057942851459654886608196730377794517601 * 4335827696985276393441849 := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogP4 * (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401) (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401 : Int) * 1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 = (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401 : Int) * 1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 := rfl
  have hBridge19 : (q11EdgeS003G013082P02LogP4 * (q11EdgeS003G013082P02LogY ^ 2)) = q11EdgeS003G013082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 4 q11EdgeS003G013082P02LogP4 q11EdgeS003G013082P02LogP5 q11EdgeS003G013082P02LogP4_exact hBridge19
theorem q11EdgeS003G013082P02LogP6_exact : (q11EdgeS003G013082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P02LogP6 := by
  have hBridge1 : q11EdgeS003G013082P02LogP6 = N3.frac (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481) (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401) := rfl
  have hBridge2 : q11EdgeS003G013082P02LogP5 = N3.frac (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401) (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249) := rfl
  have hBridge3 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hInt4 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge8 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge10 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge9.trans hBridge8
  have hInt11 : (1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (470841232260503212594132026355450822542489034061382603242052934181816720221914096771255840030114270182671829401 : Int) * (13632480888846088129081 : Int) * (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 : Int) = (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481 : Int) * 1532357422875368123439000214043042810334121330868577324447544127966978635275422834526426865431143545347304013786423000484249 * 4335827696985276393441849 := rfl
  have hBridge15 : (q11EdgeS003G013082P02LogP5 * (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481) (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481 : Int) * 6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 = (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481 : Int) * 6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 := rfl
  have hBridge19 : (q11EdgeS003G013082P02LogP5 * (q11EdgeS003G013082P02LogY ^ 2)) = q11EdgeS003G013082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02LogY ^ 2) 5 q11EdgeS003G013082P02LogP5 q11EdgeS003G013082P02LogP6 q11EdgeS003G013082P02LogP5_exact hBridge19
def q11EdgeS003G013082P02LogPositive : QI := ⟨((700406065941 : Rat) / 549755813888), ((350203032971 : Rat) / 274877906944)⟩
theorem q11EdgeS003G013082P02LogPositive_exact : logPos q11EdgeS003G013082P02LogArgument q11EdgeS003G013082P02LogK = q11EdgeS003G013082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P02LogArgument q11EdgeS003G013082P02LogK q11EdgeS003G013082P02LogDown q11EdgeS003G013082P02LogUp q11EdgeS003G013082P02LogY q11EdgeS003G013082P02LogH0 q11EdgeS003G013082P02LogP6 q11EdgeS003G013082P02LogPositive
    q11EdgeS003G013082P02LogDown_exact q11EdgeS003G013082P02LogUp_exact q11EdgeS003G013082P02LogY_exact q11EdgeS003G013082P02LogH0_exact q11EdgeS003G013082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P02LogDown = N3.frac (982753412267) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P02LogUp = N3.frac (245688353067) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G013082P02LogY = N3.frac (-116758215509) (2082265040043) := rfl
  have hBridge7 : q11EdgeS003G013082P02LogH0 = N3.frac (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388) (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865) := rfl
  have hBridge8 : q11EdgeS003G013082P02LogP6 = N3.frac (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481) (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (982753412267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982753412266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2082265040043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2082265040042 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116758215509 : Int) * 1 < (0 : Int) * 2082265040043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116758215508 rfl
  have hBridge16 : q11EdgeS003G013082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082P02LogY) = N3.frac (116758215509) (2082265040043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116758215509) (2082265040043))
  have hInt18 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116758215509 : Int) * (590577081394612074568320031195003990867845714711068827277543931264489864400280342275734539446098640588456845191871035678137388 : Int) * (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) = (-68954726144148350873901488346347878769862997896797105803003372082794390466594119243446496857922446567098978908658728838642993107814350492 : Int) * 2082265040043 * 589957607807016727524015082406571481978636712384402269912304489267286774581037791292674343190990264958712045307772855186435865 := rfl
  have hBridge22 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0) = N3.frac (-68954726144148350873901488346347878769862997896797105803003372082794390466594119243446496857922446567098978908658728838642993107814350492) (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-68954726144148350873901488346347878769862997896797105803003372082794390466594119243446496857922446567098978908658728838642993107814350492 : Int) * (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) = (-137909452288296701747802976692695757539725995793594211606006744165588780933188238486892993715844893134197957817317457677285986215628700984 : Int) * 1 * 1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) = N3.frac (-137909452288296701747802976692695757539725995793594211606006744165588780933188238486892993715844893134197957817317457677285986215628700984) (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13834647543594775990979478531384936492315712067960129329647214927267104066007204288076553337508850854743370795027429521804283190778784769544310285341023064305243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116758215509 : Int) * (6418734100472052260249587493794754795712548094322656444010927552807128247607546785314130664242809969231216392642625540331695698910481 : Int) * (13834647543594775990979478531384936492315712067960129329647214927267104066007204288076553337508850854743370795027429521804283190778784769544310285341023064305243 : Int) = (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * 2082265040043 * 6644037755784000660876852882746968569552314252689647911863112328417611158608918972320819362024661194031433368196047649617098283437179324374821936401 := rfl
  have hBridge32 : ((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) = N3.frac (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829) (13834647543594775990979478531384936492315712067960129329647214927267104066007204288076553337508850854743370795027429521804283190778784769544310285341023064305243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2082265040043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116758215509 : Int) * (-116758215509 : Int) * (4335827696985276393441849 : Int) = (13632480888846088129081 : Int) * 2082265040043 * 2082265040043 := rfl
  have hBridge37 : (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) = N3.frac (13632480888846088129081) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082P02LogY ^ 2) = (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogY) := pow_two q11EdgeS003G013082P02LogY
  have hBridge39 : (q11EdgeS003G013082P02LogY ^ 2) = N3.frac (13632480888846088129081) (4335827696985276393441849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4335827696985276393441849 - (13632480888846088129081 : Int) * 1) * (4335827696985276393441849 : Int) = (4322195216096430305312768 : Int) * 1 * 4335827696985276393441849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2)) = N3.frac (4322195216096430305312768) (4335827696985276393441849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13834647543594775990979478531384936492315712067960129329647214927267104066007204288076553337508850854743370795027429521804283190778784769544310285341023064305243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4335827696985276393441849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13791149374058861955439663881361835548344685235431574606208642914813119559807283218929493012285396687733862412995711703031520115995744950566626608682404440702976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4322195216096430305312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * 4335827696985276393441849 * (13791149374058861955439663881361835548344685235431574606208642914813119559807283218929493012285396687733862412995711703031520115995744950566626608682404440702976 : Int) = (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * 13834647543594775990979478531384936492315712067960129329647214927267104066007204288076553337508850854743370795027429521804283190778784769544310285341023064305243 * (4322195216096430305312768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))) = N3.frac (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829) (13791149374058861955439663881361835548344685235431574606208642914813119559807283218929493012285396687733862412995711703031520115995744950566626608682404440702976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13791149374058861955439663881361835548344685235431574606208642914813119559807283218929493012285396687733862412995711703031520115995744950566626608682404440702976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * (6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 : Int) = (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * 1 * 13791149374058861955439663881361835548344685235431574606208642914813119559807283218929493012285396687733862412995711703031520115995744950566626608682404440702976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2)))) = N3.frac (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829) (6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G013082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G013082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((245688353067 : Int) * 1099511627776 - (982753412267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G013082P02LogUp - q11EdgeS003G013082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (982753412267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (982753412267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (982753412267 : Int) = (1 : Int) * 1099511627776 * (982753412267 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082P02LogUp - q11EdgeS003G013082P02LogDown) / q11EdgeS003G013082P02LogDown) = N3.frac (1) (982753412267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (241345114046030084220194117923832122096031991620052555608651251009229592296627456331266127714994442035342592227424954803051602029925536634915965651942077712302080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-137909452288296701747802976692695757539725995793594211606006744165588780933188238486892993715844893134197957817317457677285986215628700984 : Int) * 6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 - (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * 1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195) * (241345114046030084220194117923832122096031991620052555608651251009229592296627456331266127714994442035342592227424954803051602029925536634915965651942077712302080 : Int) = (-27094162497043431124607421054322037104086221580093682758128316145820061279124706203998677978228329297037680439525516377872875650674326455937946364456129192896911 : Int) * 1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 * 6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) = N3.frac (-27094162497043431124607421054322037104086221580093682758128316145820061279124706203998677978228329297037680439525516377872875650674326455937946364456129192896911) (241345114046030084220194117923832122096031991620052555608651251009229592296627456331266127714994442035342592227424954803051602029925536634915965651942077712302080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (241345114046030084220194117923832122096031991620052555608651251009229592296627456331266127714994442035342592227424954803051602029925536634915965651942077712302080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23016463665583618566531574051268779954531859552388434944977879620478591184294458039404499789714283183607348654501433830552253916733316100589367451852996608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27094162497043431124607421054322037104086221580093682758128316145820061279124706203998677978228329297037680439525516377872875650674326455937946364456129192896911 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 241345114046030084220194117923832122096031991620052555608651251009229592296627456331266127714994442035342592227424954803051602029925536634915965651942077712302080) * (23016463665583618566531574051268779954531859552388434944977879620478591184294458039404499789714283183607348654501433830552253916733316100589367451852996608000000000000000000000 : Int) = (29323693102722643293547021799754683722095626189537539506623596099795806644783380383666752614410885638942020407196416272890197957330697573656829424076125611485411337225198305697 : Int) * 241345114046030084220194117923832122096031991620052555608651251009229592296627456331266127714994442035342592227424954803051602029925536634915965651942077712302080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogK : Rat) * L2.lo)) = N3.frac (29323693102722643293547021799754683722095626189537539506623596099795806644783380383666752614410885638942020407196416272890197957330697573656829424076125611485411337225198305697) (23016463665583618566531574051268779954531859552388434944977879620478591184294458039404499789714283183607348654501433830552253916733316100589367451852996608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-137909452288296701747802976692695757539725995793594211606006744165588780933188238486892993715844893134197957817317457677285986215628700984 : Int) * 6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 + (749439939397883136433731890728839180651616959612451980471195471561640657845563461214507424358647326691232022622381234857635697756798317096849829 : Int) * 1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195) * (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 : Int) = (-9031387499014459554603887734167495580951290187117012381647047758060476098480565629717542929595348093839325111404215997210430694662628807146367796191310804469627 : Int) * 1228448101843950175554164085811455511728587826783657266567564801442555559402948971034536817957146068461075716764496074563932316664676342195 * 6895574687029430977719831940680917774172342617715787303104321457406559779903641609464746506142698343866931206497855851515760057997872475283313304341202220351488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) = N3.frac (-9031387499014459554603887734167495580951290187117012381647047758060476098480565629717542929595348093839325111404215997210430694662628807146367796191310804469627) (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (982753412267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9031387499014459554603887734167495580951290187117012381647047758060476098480565629717542929595348093839325111404215997210430694662628807146367796191310804469627 : Int) * 982753412267 + (1 : Int) * 80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360) * (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 : Int) = (-9031387498932599374476810213884986495081862769206193796135491556135737073079446448137151736514327011934702986510577445899175118239104474366036343090279165511547 : Int) * 80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 * 982753412267 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogUp - q11EdgeS003G013082P02LogDown) / q11EdgeS003G013082P02LogDown)) = N3.frac (-9031387498932599374476810213884986495081862769206193796135491556135737073079446448137151736514327011934702986510577445899175118239104474366036343090279165511547) (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7672154555194539522177191350422926651510619850796144981659293206826197061431486013134833263238094394535782884833811276850751305577772033529789150617665536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9031387498932599374476810213884986495081862769206193796135491556135737073079446448137151736514327011934702986510577445899175118239104474366036343090279165511547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360) * (7672154555194539522177191350422926651510619850796144981659293206826197061431486013134833263238094394535782884833811276850751305577772033529789150617665536000000000000000000000 : Int) = (9774564367582022894013827640144183164376654776939643728602324946722915415913500723948261574025589350741347746543492216169584834209181414680283109062373404869123100113117839221 : Int) * 80448371348676694740064705974610707365343997206684185202883750336409864098875818777088709238331480678447530742474984934350534009975178878305321883980692570767360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogUp - q11EdgeS003G013082P02LogDown) / q11EdgeS003G013082P02LogDown)) + ((q11EdgeS003G013082P02LogK : Rat) * L2.hi)) = N3.frac (9774564367582022894013827640144183164376654776939643728602324946722915415913500723948261574025589350741347746543492216169584834209181414680283109062373404869123100113117839221) (7672154555194539522177191350422926651510619850796144981659293206826197061431486013134833263238094394535782884833811276850751305577772033529789150617665536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23016463665583618566531574051268779954531859552388434944977879620478591184294458039404499789714283183607348654501433830552253916733316100589367451852996608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1400812131882 : Int) * 23016463665583618566531574051268779954531859552388434944977879620478591184294458039404499789714283183607348654501433830552253916733316100589367451852996608000000000000000000000 ≤ (29323693102722643293547021799754683722095626189537539506623596099795806644783380383666752614410885638942020407196416272890197957330697573656829424076125611485411337225198305697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7656469222284634622258201664491162717386543349687160922675923213280662341207258429330822072450568488924220757536221680164441023007199993055306301173324413402652181305724239872 rfl
  have hInt115 : (29323693102722643293547021799754683722095626189537539506623596099795806644783380383666752614410885638942020407196416272890197957330697573656829424076125611485411337225198305697 : Int) * 1099511627776 < ((1400812131882 : Int)+1) * 23016463665583618566531574051268779954531859552388434944977879620478591184294458039404499789714283183607348654501433830552253916733316100589367451852996608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15359994443298983944273372386777617237145316202701274022301956407197928843087199610073677717263714694683127896965212150387812893726116107534061150679672194597347818694275760127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogK : Rat) * L2.lo))) = N3.frac (1400812131882) 1099511627776 := root129_rdn_cert (1400812131882 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7672154555194539522177191350422926651510619850796144981659293206826197061431486013134833263238094394535782884833811276850751305577772033529789150617665536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1400812131884 : Int)-1) * 7672154555194539522177191350422926651510619850796144981659293206826197061431486013134833263238094394535782884833811276850751305577772033529789150617665536000000000000000000000 < (9774564367582022894013827640144183164376654776939643728602324946722915415913500723948261574025589350741347746543492216169584834209181414680283109062373404869123100113117839221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3465497530510381604063998018940274557986637144945819736220451914107397202805585458010927483288124117629561294818625946815715593364446193472473776765139759097605132385565802495 rfl
  have hInt119 : (9774564367582022894013827640144183164376654776939643728602324946722915415913500723948261574025589350741347746543492216169584834209181414680283109062373404869123100113117839221 : Int) * 1099511627776 ≤ (1400812131884 : Int) * 7672154555194539522177191350422926651510619850796144981659293206826197061431486013134833263238094394535782884833811276850751305577772033529789150617665536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4206657024684157918113193331482652093523982705850325245438841292718799858625900555123905779949970276906221590015185330035035712213325840057315373852525776902394867614434197504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogUp - q11EdgeS003G013082P02LogDown) / q11EdgeS003G013082P02LogDown)) + ((q11EdgeS003G013082P02LogK : Rat) * L2.hi))) = N3.frac (1400812131884) 1099511627776 := root129_rup_cert (1400812131884 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082P02LogPositive.lo = N3.frac (700406065941) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G013082P02LogPositive.hi = N3.frac (350203032971) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1400812131882 : Int) * 549755813888 = (700406065941 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogK : Rat) * L2.lo))) = q11EdgeS003G013082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1400812131884 : Int) * 274877906944 = (350203032971 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082P02LogY * q11EdgeS003G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P02LogY) * q11EdgeS003G013082P02LogP6) / ((1 : Rat) - (q11EdgeS003G013082P02LogY ^ 2))))) + ((q11EdgeS003G013082P02LogUp - q11EdgeS003G013082P02LogDown) / q11EdgeS003G013082P02LogDown)) + ((q11EdgeS003G013082P02LogK : Rat) * L2.hi))) = q11EdgeS003G013082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082P02LogValue : QI := ⟨((700406065941 : Rat) / 549755813888), ((350203032971 : Rat) / 274877906944)⟩
theorem q11EdgeS003G013082P02LogValue_exact : logI q11EdgeS003G013082P02LogArgument = q11EdgeS003G013082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P02LogArgument q11EdgeS003G013082P02LogK q11EdgeS003G013082P02LogPositive q11EdgeS003G013082P02LogValue q11EdgeS003G013082P02LogK_exact q11EdgeS003G013082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P02LogArgument = N3.frac (5736499966539398432839255517713790764954121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (5736499966539398432839255517713790764954121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5736499966539398432839255517713790764954120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P02LogPositive.lo = N3.frac (700406065941) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G013082P02LogPositive.hi = N3.frac (350203032971) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G013082P02LogValue.lo = N3.frac (700406065941) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G013082P02LogValue.hi = N3.frac (350203032971) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (700406065941 : Int) * 549755813888 = (700406065941 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G013082P02LogPositive.lo = q11EdgeS003G013082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (350203032971 : Int) * 274877906944 = (350203032971 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G013082P02LogPositive.hi = q11EdgeS003G013082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P02AtanMagnitude : Rat := ((2372146657935631092989 : Rat) / 330787242475000000000)
def q11EdgeS003G013082P02AtanReduced : Rat := ((330787242475000000000 : Rat) / 2372146657935631092989)
def q11EdgeS003G013082P02AtanRatio : Rat := ((-61705746355037123117 : Rat) / 577610227895148492468)
def q11EdgeS003G013082P02AtanDown : Rat := ((-7341259549 : Rat) / 68719476736)
def q11EdgeS003G013082P02AtanUp : Rat := ((-117460152783 : Rat) / 1099511627776)
def q11EdgeS003G013082P02AtanIndex : Nat := 1
theorem q11EdgeS003G013082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P02AtanArgument = q11EdgeS003G013082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P02AtanArgument = N3.frac (2372146657935631092989) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (2372146657935631092989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2372146657935631092989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P02AtanMagnitude = N3.frac (2372146657935631092989) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2372146657935631092989 : Int) * 330787242475000000000 = (2372146657935631092989 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082P02AtanArgument = q11EdgeS003G013082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P02AtanMagnitude = q11EdgeS003G013082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P02AtanMagnitude = N3.frac (2372146657935631092989) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (2372146657935631092989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2041359415460631092988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (2372146657935631092989 : Int) = (330787242475000000000 : Int) * 1 * (2372146657935631092989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P02AtanMagnitude) = N3.frac (330787242475000000000) (2372146657935631092989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P02AtanReduced = N3.frac (330787242475000000000) (2372146657935631092989) := rfl
  have hInt14 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 2372146657935631092989 = (330787242475000000000 : Int) * 2372146657935631092989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P02AtanMagnitude) = q11EdgeS003G013082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P02AtanIndex_exact : atIdx q11EdgeS003G013082P02AtanReduced = q11EdgeS003G013082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P02AtanReduced = N3.frac (330787242475000000000) (2372146657935631092989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2372146657935631092989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372146657935631092988 rfl
  have hInt12 : (1 : Int) * 2372146657935631092989 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274151281864368907011 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2372146657935631092989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372146657935631092988 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (330787242475000000000 : Int) * 8 < (3 : Int) * 2372146657935631092989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4470142034006893278966 rfl
  have hBridge25 : q11EdgeS003G013082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P02AtanIndex]
theorem q11EdgeS003G013082P02AtanRatio_exact : (q11EdgeS003G013082P02AtanReduced - (q11EdgeS003G013082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P02AtanReduced * ((q11EdgeS003G013082P02AtanIndex : Rat) / 4)) = q11EdgeS003G013082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P02AtanReduced = N3.frac (330787242475000000000) (2372146657935631092989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9488586631742524371956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 4 - (1 : Int) * 2372146657935631092989) * (9488586631742524371956 : Int) = (-1048997688035631092989 : Int) * 2372146657935631092989 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P02AtanReduced - ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1048997688035631092989) (9488586631742524371956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (1 : Int) * (2372146657935631092989 : Int) = (82696810618750000000 : Int) * 2372146657935631092989 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P02AtanReduced * ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (82696810618750000000) (2372146657935631092989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2372146657935631092989 + (82696810618750000000 : Int) * 1) * (2372146657935631092989 : Int) = (2454843468554381092989 : Int) * 1 * 2372146657935631092989 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P02AtanReduced * ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2454843468554381092989) (2372146657935631092989) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9488586631742524371956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2372146657935631092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577610227895148492468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2454843468554381092989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1048997688035631092989 : Int) * 2372146657935631092989 * (577610227895148492468 : Int) = (-61705746355037123117 : Int) * 9488586631742524371956 * (2454843468554381092989 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P02AtanReduced - ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P02AtanReduced * ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61705746355037123117) (577610227895148492468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P02AtanRatio = N3.frac (-61705746355037123117) (577610227895148492468) := rfl
  have hInt35 : (577610227895148492468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (577610227895148492468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-61705746355037123117 : Int) * 577610227895148492468 = (-61705746355037123117 : Int) * 577610227895148492468 := rfl
  have hBridge38 : ((q11EdgeS003G013082P02AtanReduced - ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P02AtanReduced * ((q11EdgeS003G013082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P02AtanDown_exact : rdn q11EdgeS003G013082P02AtanRatio = q11EdgeS003G013082P02AtanDown := by
  have hBridge1 : q11EdgeS003G013082P02AtanRatio = N3.frac (-61705746355037123117) (577610227895148492468) := rfl
  have hInt2 : 0 < (577610227895148492468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117460152784 : Int) * 577610227895148492468 ≤ (-61705746355037123117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205354602377764333120 rfl
  have hInt4 : (-61705746355037123117 : Int) * 1099511627776 < ((-117460152784 : Int)+1) * 577610227895148492468 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372255625517384159347 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P02AtanRatio) = N3.frac (-117460152784) 1099511627776 := root129_rdn_cert (-117460152784 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117460152784 : Int) * 68719476736 = (-7341259549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P02AtanRatio) = q11EdgeS003G013082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P02AtanUp_exact : rup q11EdgeS003G013082P02AtanRatio = q11EdgeS003G013082P02AtanUp := by
  have hBridge1 : q11EdgeS003G013082P02AtanRatio = N3.frac (-61705746355037123117) (577610227895148492468) := rfl
  have hInt2 : 0 < (577610227895148492468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117460152783 : Int)-1) * 577610227895148492468 < (-61705746355037123117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205354602377764333119 rfl
  have hInt4 : (-61705746355037123117 : Int) * 1099511627776 ≤ (-117460152783 : Int) * 577610227895148492468 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372255625517384159348 rfl
  have hBridge5 : (rup q11EdgeS003G013082P02AtanRatio) = N3.frac (-117460152783) 1099511627776 := root129_rup_cert (-117460152783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P02AtanUp = N3.frac (-117460152783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117460152783 : Int) * 1099511627776 = (-117460152783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P02AtanRatio) = q11EdgeS003G013082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P02AtanH0 : Rat := ((8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS003G013082P02AtanH1 : Rat := ((570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS003G013082P02AtanH2 : Rat := ((72391719841005898415021363898618501037768623249512671261674582986173 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G013082P02AtanH3 : Rat := ((2188359673512932279314680326849844283990822255 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G013082P02AtanH4 : Rat := ((51460984485674044200047 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G013082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P02AtanP1 : Rat := ((53894091765783683401 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G013082P02AtanP2 : Rat := ((2904573127258712625482016745203002926801 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G013082P02AtanP3 : Rat := ((156539330660910346880315201540456649437796311662853361730201 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G013082P02AtanP4 : Rat := ((8436545051593457608248294742345095181900255586260835770295392753779772164093601 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G013082P02AtanP5 : Rat := ((454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G013082P02AtanP6 : Rat := ((24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G013082P02AtanH6_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 6 0 = q11EdgeS003G013082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P02AtanH5_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 5 1 = q11EdgeS003G013082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53894091765783683401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH6)) = q11EdgeS003G013082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P02AtanDown ^ 2) 5 0 q11EdgeS003G013082P02AtanH6 q11EdgeS003G013082P02AtanH5 q11EdgeS003G013082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a81257a4009e17c0 : q11EdgeS003G013082P02AtanH4 = N3.frac (51460984485674044200047) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanH4_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 4 2 = q11EdgeS003G013082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH4 = N3.frac (51460984485674044200047) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a81257a4009e17c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53894091765783683401 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-53894091765783683401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH5) = N3.frac (-53894091765783683401) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-53894091765783683401 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51460984485674044200047 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH5)) = N3.frac (51460984485674044200047) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51460984485674044200047 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51460984485674044200047 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH5)) = q11EdgeS003G013082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P02AtanDown ^ 2) 4 1 q11EdgeS003G013082P02AtanH5 q11EdgeS003G013082P02AtanH4 q11EdgeS003G013082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f588cb274a2be42d : q11EdgeS003G013082P02AtanH3 = N3.frac (2188359673512932279314680326849844283990822255) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanH3_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 3 3 = q11EdgeS003G013082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH3 = N3.frac (2188359673512932279314680326849844283990822255) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f588cb274a2be42d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P02AtanH4 = N3.frac (51460984485674044200047) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a81257a4009e17c0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-53894091765783683401 : Int) * (51460984485674044200047 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2773443020228487385336540306049072157319847 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH4) = N3.frac (-2773443020228487385336540306049072157319847) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2773443020228487385336540306049072157319847 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2188359673512932279314680326849844283990822255 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH4)) = N3.frac (2188359673512932279314680326849844283990822255) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2188359673512932279314680326849844283990822255 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2188359673512932279314680326849844283990822255 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH4)) = q11EdgeS003G013082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P02AtanDown ^ 2) 3 2 q11EdgeS003G013082P02AtanH4 q11EdgeS003G013082P02AtanH3 q11EdgeS003G013082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cef383dbb763a08e : q11EdgeS003G013082P02AtanH2 = N3.frac (72391719841005898415021363898618501037768623249512671261674582986173) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanH2_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 2 4 = q11EdgeS003G013082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH2 = N3.frac (72391719841005898415021363898618501037768623249512671261674582986173) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_cef383dbb763a08e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P02AtanH3 = N3.frac (2188359673512932279314680326849844283990822255) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f588cb274a2be42d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53894091765783683401 : Int) * (2188359673512932279314680326849844283990822255 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-117939657060846393327165857233021711845135572613572567512584889255 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH3) = N3.frac (-117939657060846393327165857233021711845135572613572567512584889255) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-117939657060846393327165857233021711845135572613572567512584889255 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72391719841005898415021363898618501037768623249512671261674582986173 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH3)) = N3.frac (72391719841005898415021363898618501037768623249512671261674582986173) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72391719841005898415021363898618501037768623249512671261674582986173 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72391719841005898415021363898618501037768623249512671261674582986173 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH3)) = q11EdgeS003G013082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P02AtanDown ^ 2) 2 3 q11EdgeS003G013082P02AtanH3 q11EdgeS003G013082P02AtanH2 q11EdgeS003G013082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dda7153e4ad686e4 : q11EdgeS003G013082P02AtanH1 = N3.frac (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanH1_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 1 5 = q11EdgeS003G013082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH1 = N3.frac (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dda7153e4ad686e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P02AtanH2 = N3.frac (72391719841005898415021363898618501037768623249512671261674582986173) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_cef383dbb763a08e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53894091765783683401 : Int) * (72391719841005898415021363898618501037768623249512671261674582986173 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3901485992194075288294668122118548103603977878341748940626234064831859486315205792614373 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH2) = N3.frac (-3901485992194075288294668122118548103603977878341748940626234064831859486315205792614373) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3901485992194075288294668122118548103603977878341748940626234064831859486315205792614373 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH2)) = N3.frac (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH2)) = q11EdgeS003G013082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P02AtanDown ^ 2) 1 4 q11EdgeS003G013082P02AtanH2 q11EdgeS003G013082P02AtanH1 q11EdgeS003G013082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d358f2eea402f2a7 : q11EdgeS003G013082P02AtanH0 = N3.frac (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanH0_exact : hsum (-q11EdgeS003G013082P02AtanDown ^ 2) 0 6 = q11EdgeS003G013082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge8 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (-53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P02AtanH0 = N3.frac (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d358f2eea402f2a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P02AtanH1 = N3.frac (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dda7153e4ad686e4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53894091765783683401 : Int) * (570506852061109496401171828487459522212422876292594864703109659246767359563160842948065307 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-30746948637989811336874745928009052240773815282115617232420334470988828688938198525896032548382463541159869107 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH1) = N3.frac (-30746948637989811336874745928009052240773815282115617232420334470988828688938198525896032548382463541159869107) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-30746948637989811336874745928009052240773815282115617232420334470988828688938198525896032548382463541159869107 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH1)) = N3.frac (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P02AtanDown ^ 2)) * q11EdgeS003G013082P02AtanH1)) = q11EdgeS003G013082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P02AtanDown ^ 2) 0 5 q11EdgeS003G013082P02AtanH1 q11EdgeS003G013082P02AtanH0 q11EdgeS003G013082P02AtanH1_exact hBridge33
theorem q11EdgeS003G013082P02AtanP0_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dade9903b5560afb : q11EdgeS003G013082P02AtanP1 = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanP1_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP1 = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dade9903b5560afb
  have hBridge2 : q11EdgeS003G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge10 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53894091765783683401 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02AtanP0 * (q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53894091765783683401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (53894091765783683401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P02AtanP0 * (q11EdgeS003G013082P02AtanDown ^ 2)) = q11EdgeS003G013082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02AtanDown ^ 2) 0 q11EdgeS003G013082P02AtanP0 q11EdgeS003G013082P02AtanP1 q11EdgeS003G013082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c55960727182327 : q11EdgeS003G013082P02AtanP2 = N3.frac (2904573127258712625482016745203002926801) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanP2_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP2 = N3.frac (2904573127258712625482016745203002926801) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c55960727182327
  have hBridge2 : q11EdgeS003G013082P02AtanP1 = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dade9903b5560afb
  have hBridge3 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge10 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53894091765783683401 : Int) * (53894091765783683401 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2904573127258712625482016745203002926801 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02AtanP1 * (q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (2904573127258712625482016745203002926801) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2904573127258712625482016745203002926801 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2904573127258712625482016745203002926801 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P02AtanP1 * (q11EdgeS003G013082P02AtanDown ^ 2)) = q11EdgeS003G013082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02AtanDown ^ 2) 1 q11EdgeS003G013082P02AtanP1 q11EdgeS003G013082P02AtanP2 q11EdgeS003G013082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c20ad52030f8e887 : q11EdgeS003G013082P02AtanP3 = N3.frac (156539330660910346880315201540456649437796311662853361730201) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanP3_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP3 = N3.frac (156539330660910346880315201540456649437796311662853361730201) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c20ad52030f8e887
  have hBridge2 : q11EdgeS003G013082P02AtanP2 = N3.frac (2904573127258712625482016745203002926801) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c55960727182327
  have hBridge3 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge10 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2904573127258712625482016745203002926801 : Int) * (53894091765783683401 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (156539330660910346880315201540456649437796311662853361730201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02AtanP2 * (q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (156539330660910346880315201540456649437796311662853361730201) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156539330660910346880315201540456649437796311662853361730201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (156539330660910346880315201540456649437796311662853361730201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P02AtanP2 * (q11EdgeS003G013082P02AtanDown ^ 2)) = q11EdgeS003G013082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02AtanDown ^ 2) 2 q11EdgeS003G013082P02AtanP2 q11EdgeS003G013082P02AtanP3 q11EdgeS003G013082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0a7cac99b1c5b61 : q11EdgeS003G013082P02AtanP4 = N3.frac (8436545051593457608248294742345095181900255586260835770295392753779772164093601) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanP4_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP4 = N3.frac (8436545051593457608248294742345095181900255586260835770295392753779772164093601) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c0a7cac99b1c5b61
  have hBridge2 : q11EdgeS003G013082P02AtanP3 = N3.frac (156539330660910346880315201540456649437796311662853361730201) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c20ad52030f8e887
  have hBridge3 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge10 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156539330660910346880315201540456649437796311662853361730201 : Int) * (53894091765783683401 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (8436545051593457608248294742345095181900255586260835770295392753779772164093601 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02AtanP3 * (q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (8436545051593457608248294742345095181900255586260835770295392753779772164093601) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8436545051593457608248294742345095181900255586260835770295392753779772164093601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (8436545051593457608248294742345095181900255586260835770295392753779772164093601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P02AtanP3 * (q11EdgeS003G013082P02AtanDown ^ 2)) = q11EdgeS003G013082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02AtanDown ^ 2) 3 q11EdgeS003G013082P02AtanP3 q11EdgeS003G013082P02AtanP4 q11EdgeS003G013082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_548ab1fb6c86f56c : q11EdgeS003G013082P02AtanP5 = N3.frac (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanP5_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP5 = N3.frac (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_548ab1fb6c86f56c
  have hBridge2 : q11EdgeS003G013082P02AtanP4 = N3.frac (8436545051593457608248294742345095181900255586260835770295392753779772164093601) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c0a7cac99b1c5b61
  have hBridge3 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge10 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8436545051593457608248294742345095181900255586260835770295392753779772164093601 : Int) * (53894091765783683401 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02AtanP4 * (q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P02AtanP4 * (q11EdgeS003G013082P02AtanDown ^ 2)) = q11EdgeS003G013082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02AtanDown ^ 2) 4 q11EdgeS003G013082P02AtanP4 q11EdgeS003G013082P02AtanP5 q11EdgeS003G013082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68fbd7081cd03b6a : q11EdgeS003G013082P02AtanP6 = N3.frac (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanP6_exact : (q11EdgeS003G013082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P02AtanP6 = N3.frac (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_68fbd7081cd03b6a
  have hBridge2 : q11EdgeS003G013082P02AtanP5 = N3.frac (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_548ab1fb6c86f56c
  have hBridge3 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7341259549 : Int) * (-7341259549 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53894091765783683401 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P02AtanDown ^ 2) = (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanDown) := pow_two q11EdgeS003G013082P02AtanDown
  have hBridge10 : (q11EdgeS003G013082P02AtanDown ^ 2) = N3.frac (53894091765783683401) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (454679933196746044131293499076494940307123164550715662170504498878490639780366057797857768314017001 : Int) * (53894091765783683401 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P02AtanP5 * (q11EdgeS003G013082P02AtanDown ^ 2)) = N3.frac (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P02AtanP5 * (q11EdgeS003G013082P02AtanDown ^ 2)) = q11EdgeS003G013082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P02AtanDown ^ 2) 5 q11EdgeS003G013082P02AtanP5 q11EdgeS003G013082P02AtanP6 q11EdgeS003G013082P02AtanP5_exact hBridge19
def q11EdgeS003G013082P02AtanSeries : QI := ⟨((-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177 : Rat) / (3465 * 2 ^ 468)), ((-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247 : Rat) / (3465 * 2 ^ 468))⟩
def q11EdgeS003G013082P02AtanShifted : QI := ⟨((34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663 : Rat) / (330448150634765625 * 2 ^ 468)), ((34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521 : Rat) / (330448150634765625 * 2 ^ 468))⟩
def q11EdgeS003G013082P02AtanPositive : QI := ⟨((360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399 : Rat) / (330448150634765625 * 2 ^ 468)), ((360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777 : Rat) / (330448150634765625 * 2 ^ 468))⟩
def q11EdgeS003G013082P02AtanValue : QI := ⟨((1574768286609 : Rat) / 1099511627776), ((1574768286611 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_14e088d6e775c6f9 : q11EdgeS003G013082P02AtanSeries.lo = N3.frac (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2900dedd3311b6f5 : q11EdgeS003G013082P02AtanSeries.hi = N3.frac (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanSeries_exact : atser q11EdgeS003G013082P02AtanRatio = q11EdgeS003G013082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P02AtanRatio q11EdgeS003G013082P02AtanDown q11EdgeS003G013082P02AtanUp q11EdgeS003G013082P02AtanH0 q11EdgeS003G013082P02AtanP6 q11EdgeS003G013082P02AtanSeries
    q11EdgeS003G013082P02AtanDown_exact q11EdgeS003G013082P02AtanUp_exact q11EdgeS003G013082P02AtanH0_exact q11EdgeS003G013082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P02AtanDown = N3.frac (-7341259549) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G013082P02AtanUp = N3.frac (-117460152783) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P02AtanH0 = N3.frac (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d358f2eea402f2a7
  have hBridge7 : q11EdgeS003G013082P02AtanP6 = N3.frac (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_68fbd7081cd03b6a
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7341259549 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7341259548 rfl
  have hBridge11 : q11EdgeS003G013082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7341259549 : Int) * (8106953100673342323300175521947043747615966216685212734768342881888115443333180058075820996854841092464494822733 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-59515246863613332660673258743869793984506457973101721116214501484567306647984076489885495459175301136932564560849698527417 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanH0) = N3.frac (-59515246863613332660673258743869793984506457973101721116214501484567306647984076489885495459175301136932564560849698527417) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P02AtanDown) = N3.frac (7341259549) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7341259549) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7341259549 : Int) * (24504562043765826218226750289374669247355751027432643159560896026016462132583503994578783551133729334050695644315500401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (179894350097858827644431688409110303850867050230206452549435958597989505062025552740081138977564620249581080248923874887554579149 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) = N3.frac (179894350097858827644431688409110303850867050230206452549435958597989505062025552740081138977564620249581080248923874887554579149) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (179894350097858827644431688409110303850867050230206452549435958597989505062025552740081138977564620249581080248923874887554579149 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13838026930604525203417822185316177219297465402323573273033535276768423466309657903083164536735740019198544634532605760581121473 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) / (13 : Rat)) = N3.frac (13838026930604525203417822185316177219297465402323573273033535276768423466309657903083164536735740019198544634532605760581121473) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-59515246863613332660673258743869793984506457973101721116214501484567306647984076489885495459175301136932564560849698527417 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (13838026930604525203417822185316177219297465402323573273033535276768423466309657903083164536735740019198544634532605760581121473 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanH0) - (((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) / (13 : Rat))) = N3.frac (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-59515246863613332660673258743869793984506457973101721116214501484567306647984076489885495459175301136932564560849698527417 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (13838026930604525203417822185316177219297465402323573273033535276768423466309657903083164536735740019198544634532605760581121473 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (-281052807008392428378641942414340227686351751410307973615214026631724583781842417734229986456390139567352388238444014673981595829246319893999287 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanH0) + (((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) / (13 : Rat))) = N3.frac (-281052807008392428378641942414340227686351751410307973615214026631724583781842417734229986456390139567352388238444014673981595829246319893999287) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-117460152783 : Int) * 68719476736 - (-7341259549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G013082P02AtanUp - q11EdgeS003G013082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-281052807008392428378641942414340227686351751410307973615214026631724583781842417734229986456390139567352388238444014673981595829246319893999287 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 468 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanH0) + (((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P02AtanUp - q11EdgeS003G013082P02AtanDown)) = N3.frac (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P02AtanSeries.lo = N3.frac (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14e088d6e775c6f9
  have hBridge53 : q11EdgeS003G013082P02AtanSeries.hi = N3.frac (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2900dedd3311b6f5
  have hInt54 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanH0) - (((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) / (13 : Rat))) = q11EdgeS003G013082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P02AtanDown * q11EdgeS003G013082P02AtanH0) + (((-q11EdgeS003G013082P02AtanDown) * q11EdgeS003G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P02AtanUp - q11EdgeS003G013082P02AtanDown)) = q11EdgeS003G013082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_176092df7df6d9b6 : q11EdgeS003G013082P02AtanShifted.lo = N3.frac (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbd00163e010b116 : q11EdgeS003G013082P02AtanShifted.hi = N3.frac (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanShifted_exact : atanS q11EdgeS003G013082P02AtanReduced = q11EdgeS003G013082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P02AtanReduced q11EdgeS003G013082P02AtanRatio q11EdgeS003G013082P02AtanIndex q11EdgeS003G013082P02AtanSeries q11EdgeS003G013082P02AtanShifted
    q11EdgeS003G013082P02AtanIndex_exact q11EdgeS003G013082P02AtanRatio_exact q11EdgeS003G013082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P02AtanSeries.lo = N3.frac (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14e088d6e775c6f9
  have hBridge9 : q11EdgeS003G013082P02AtanSeries.hi = N3.frac (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2900dedd3311b6f5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (-281052807008488325905271031773999913194095992518437705050452128994506706181310422908851512385658505897591966916777060588298906787167147065807177 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P02AtanSeries.lo) = N3.frac (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (-281052807005990603256109786542230426399337805152206159998669725523483155845135002026343363260431761738064677328917149537486279985149471029784247 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P02AtanSeries.hi) = N3.frac (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P02AtanShifted.lo = N3.frac (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_176092df7df6d9b6
  have hBridge21 : q11EdgeS003G013082P02AtanShifted.hi = N3.frac (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cbd00163e010b116
  have hInt22 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P02AtanSeries.lo) = q11EdgeS003G013082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P02AtanSeries.hi) = q11EdgeS003G013082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8191b9b159c4540e : q11EdgeS003G013082P02AtanPositive.lo = N3.frac (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad78599d49690d2c : q11EdgeS003G013082P02AtanPositive.hi = N3.frac (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P02AtanPositive_exact : atanP q11EdgeS003G013082P02AtanMagnitude = q11EdgeS003G013082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P02AtanMagnitude q11EdgeS003G013082P02AtanReduced q11EdgeS003G013082P02AtanShifted q11EdgeS003G013082P02AtanPositive
    q11EdgeS003G013082P02AtanReduced_exact q11EdgeS003G013082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P02AtanMagnitude = N3.frac (2372146657935631092989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (2372146657935631092989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2041359415460631092988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P02AtanShifted.lo = N3.frac (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_176092df7df6d9b6
  have hBridge24 : q11EdgeS003G013082P02AtanShifted.hi = N3.frac (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cbd00163e010b116
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) - (34894498359367324443976444216536142235502666332296275064643828619581787632269405539879666321235526920027105577542790603352890001861780149713567131741130806521 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P02AtanShifted.hi) = N3.frac (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) - (34894498359129123049471619145965508393945144860203765538095421817790375056809634642826549273078387242825300419813734055392015376991627263217283651042481318663 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) = (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P02AtanShifted.lo) = N3.frac (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P02AtanPositive.lo = N3.frac (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8191b9b159c4540e
  have hBridge46 : q11EdgeS003G013082P02AtanPositive.hi = N3.frac (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad78599d49690d2c
  have hInt47 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P02AtanShifted.hi) = q11EdgeS003G013082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) = (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P02AtanShifted.lo) = q11EdgeS003G013082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P02AtanValue_exact : atanI q11EdgeS003G013082P02AtanArgument = q11EdgeS003G013082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P02AtanArgument q11EdgeS003G013082P02AtanMagnitude q11EdgeS003G013082P02AtanPositive q11EdgeS003G013082P02AtanValue
    q11EdgeS003G013082P02AtanMagnitude_exact q11EdgeS003G013082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P02AtanArgument = N3.frac (2372146657935631092989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (2372146657935631092989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2372146657935631092989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P02AtanPositive.lo = N3.frac (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8191b9b159c4540e
  have hBridge10 : q11EdgeS003G013082P02AtanPositive.hi = N3.frac (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777) (((330448150634765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad78599d49690d2c
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1574768286609 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) ≤ (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227998900470715025630510431570903355975755269850728450061328410596985516107401956270346437023841578217965528402355959237854871130759347900822375835040034586624 rfl
  have hInt13 : (360709956450137038153147483873421522674161560331756059250637790255660199249416263440663995456455170997314853685583933936720151122782483755887231453959268379399 : Int) * 1099511627776 < ((1574768286609 : Int)+1) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23850717497712761944830267862290215177781461627427257826207943419105997223890424162178762048477497248838685334215271416114868333555630403177624164959965413375 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P02AtanPositive.lo) = N3.frac (1574768286609) 1099511627776 := root129_rdn_cert (1574768286609 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1574768286611 : Int)-1) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) < (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 238054486897358509920570294915058297096590564690216839905666295072116428132058896593076513303632651402148666335803841426486569922547075007411492253704180989951 rfl
  have hInt17 : (360709956450375239548911557033834295453595785301014536632953880714842390364313716107797570071268772576679284838674585862015046816335492795653363631979492758777 : Int) * 1099511627776 ≤ (1574768286611 : Int) * ((330448150634765625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13795131071069277654770404518135274056946166787938867981870058943975085199233483839448685768686424064655547400767389227483169541767903296588507746295819010048 rfl
  have hBridge18 : (rup q11EdgeS003G013082P02AtanPositive.hi) = N3.frac (1574768286611) 1099511627776 := root129_rup_cert (1574768286611 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P02AtanValue.lo = N3.frac (1574768286609) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082P02AtanValue.hi = N3.frac (1574768286611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1574768286609 : Int) * 1099511627776 = (1574768286609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P02AtanPositive.lo) = q11EdgeS003G013082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574768286611 : Int) * 1099511627776 = (1574768286611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P02AtanPositive.hi) = q11EdgeS003G013082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P02 : EV := ⟨⟨((-5252652681 : Rat) / 17179869184), ((-84042442895 : Rat) / 274877906944)⟩, ⟨((700406065941 : Rat) / 1099511627776), ((350203032971 : Rat) / 549755813888)⟩, ⟨((1574768286609 : Rat) / 1099511627776), ((1574768286611 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082P02AtU_exact : edge q11EdgeS003G013082P02U q11EdgeS003G013082Y = q11EdgeS003G013082P02 := by
  refine q11Edge082_exact q11EdgeS003G013082P02U q11EdgeS003G013082Y q11EdgeS003G013082P02LogArgument q11EdgeS003G013082P02AtanArgument q11EdgeS003G013082P02LogValue q11EdgeS003G013082P02AtanValue q11EdgeS003G013082P02
    q11EdgeS003G013082P02LogArgument_exact q11EdgeS003G013082P02AtanArgument_exact q11EdgeS003G013082P02LogValue_exact q11EdgeS003G013082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P02U = N3.frac (2372146657935631092989) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (2372146657935631092989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2372146657935631092989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P02LogValue.lo = N3.frac (700406065941) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G013082P02LogValue.hi = N3.frac (350203032971) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (700406065941 : Int) * (1099511627776 : Int) = (700406065941 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) = N3.frac (700406065941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (350203032971 : Int) * (549755813888 : Int) = (350203032971 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) = N3.frac (350203032971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P02AtanValue.lo = N3.frac (1574768286609) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082P02AtanValue.hi = N3.frac (1574768286611) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((700406065941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-399105561835 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) - (1 : Rat)) = N3.frac (-399105561835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2372146657935631092989 : Int) * (-399105561835 : Int) * (278548585442924635225415745536000 : Int) = (-189347384934083521726533994894963 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) - (1 : Rat))) = N3.frac (-189347384934083521726533994894963) (278548585442924635225415745536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1574768286609 : Int) * (4352321647545697425397121024 : Int) = (1627853934576473682866484375 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.lo) = N3.frac (1627853934576473682866484375) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (278548585442924635225415745536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-189347384934083521726533994894963 : Int) * 4352321647545697425397121024 + (1627853934576473682866484375 : Int) * 278548585442924635225415745536000) * (278548585442924635225415745536000 : Int) = (-85164733121189206023078994894963 : Int) * 278548585442924635225415745536000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.lo)) = N3.frac (-85164733121189206023078994894963) (278548585442924635225415745536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((350203032971 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-199552780917 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) - (1 : Rat)) = N3.frac (-199552780917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2372146657935631092989 : Int) * (-199552780917 : Int) * (696371463607311588063539363840000 : Int) = (-473368462334022730987367171690913 : Int) * 1266692313233418805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) - (1 : Rat))) = N3.frac (-473368462334022730987367171690913) (696371463607311588063539363840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1574768286611 : Int) * (4352321647545697425397121024 : Int) = (1627853934578541103131953125 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.hi) = N3.frac (1627853934578541103131953125) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-473368462334022730987367171690913 : Int) * 4352321647545697425397121024 + (1627853934578541103131953125 : Int) * 696371463607311588063539363840000) * (696371463607311588063539363840000 : Int) = (-212911832801456154486254671690913 : Int) * 696371463607311588063539363840000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.hi)) = N3.frac (-212911832801456154486254671690913) (696371463607311588063539363840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (278548585442924635225415745536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-336169771584 : Int) * 278548585442924635225415745536000 ≤ (-85164733121189206023078994894963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206917101337922427879425375731712 rfl
  have hInt80 : (-85164733121189206023078994894963 : Int) * 1099511627776 < ((-336169771584 : Int)+1) * 278548585442924635225415745536000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71631484105002207345990369804287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.lo))) = N3.frac (-336169771584) 1099511627776 := root129_rdn_cert (-336169771584 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (696371463607311588063539363840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-336169771580 : Int)-1) * 696371463607311588063539363840000 < (-212911832801456154486254671690913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95984198539194967934632053440511 rfl
  have hInt84 : (-212911832801456154486254671690913 : Int) * 1099511627776 ≤ (-336169771580 : Int) * 696371463607311588063539363840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600387265068116620128907310399488 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.hi))) = N3.frac (-336169771580) 1099511627776 := root129_rup_cert (-336169771580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P02.g.lo = N3.frac (-5252652681) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-336169771584 : Int) * 17179869184 = (-5252652681 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.lo))) = q11EdgeS003G013082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P02.g.hi = N3.frac (-84042442895) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-336169771580 : Int) * 274877906944 = (-84042442895 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P02AtanValue.hi))) = q11EdgeS003G013082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P02.l.lo = N3.frac (700406065941) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (700406065941 : Int) * 1099511627776 = (700406065941 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.lo) = q11EdgeS003G013082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P02.l.hi = N3.frac (350203032971) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (350203032971 : Int) * 549755813888 = (350203032971 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P02LogValue.hi) = q11EdgeS003G013082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P02.a.lo = N3.frac (1574768286609) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1574768286609 : Int) * 1099511627776 = (1574768286609 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082P02AtanValue.lo = q11EdgeS003G013082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P02.a.hi = N3.frac (1574768286611) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1574768286611 : Int) * 1099511627776 = (1574768286611 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082P02AtanValue.hi = q11EdgeS003G013082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P02_exact : edge (q11EdgeS003G013082X - pinnedEdge 2) q11EdgeS003G013082Y = q11EdgeS003G013082P02 := by
  rw [q11EdgeS003G013082P02U_exact]
  exact q11EdgeS003G013082P02AtU_exact

end Li2Lean.P0.Q11Data
end
