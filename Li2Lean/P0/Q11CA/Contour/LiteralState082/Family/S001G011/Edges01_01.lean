/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082P01U : Rat := ((5076449258464076051327 : Rat) / 2503904686854386802500)
def q11EdgeS001G011082P01LogArgument : Rat := ((25821528494593192194520029712147260338460929 : Rat) / 6269538680851364833602589838286174006250000)
def q11EdgeS001G011082P01AtanArgument : Rat := ((5076449258464076051327 : Rat) / 226255211725000000000)
theorem q11EdgeS001G011082P01U_exact : q11EdgeS001G011082X - pinnedEdge 1 = q11EdgeS001G011082P01U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (12 : Int) * 5007809373708773605000) * (2503904686854386802500 : Int) = (5076449258464076051327 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 1) = N3.frac (5076449258464076051327) (2503904686854386802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P01U = N3.frac (5076449258464076051327) (2503904686854386802500) := rfl
  have hInt9 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076449258464076051327 : Int) * 2503904686854386802500 = (5076449258464076051327 : Int) * 2503904686854386802500 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 1) = q11EdgeS001G011082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P01LogArgument_exact : q11EdgeS001G011082P01U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P01LogArgument := by
  have hBridge1 : q11EdgeS001G011082P01U = N3.frac (5076449258464076051327) (2503904686854386802500) := rfl
  have hInt2 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076449258464076051327 : Int) * (5076449258464076051327 : Int) * (6269538680851364833602589838286174006250000 : Int) = (25770337073760467617044404712147260338460929 : Int) * 2503904686854386802500 * 2503904686854386802500 := rfl
  have hBridge6 : (q11EdgeS001G011082P01U * q11EdgeS001G011082P01U) = N3.frac (25770337073760467617044404712147260338460929) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01U ^ 2) = (q11EdgeS001G011082P01U * q11EdgeS001G011082P01U) := pow_two q11EdgeS001G011082P01U
  have hBridge8 : (q11EdgeS001G011082P01U ^ 2) = N3.frac (25770337073760467617044404712147260338460929) (6269538680851364833602589838286174006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25770337073760467617044404712147260338460929 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 6269538680851364833602589838286174006250000) * (6269538680851364833602589838286174006250000 : Int) = (25821528494593192194520029712147260338460929 : Int) * 6269538680851364833602589838286174006250000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P01U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (25821528494593192194520029712147260338460929) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P01LogArgument = N3.frac (25821528494593192194520029712147260338460929) (6269538680851364833602589838286174006250000) := rfl
  have hInt23 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25821528494593192194520029712147260338460929 : Int) * 6269538680851364833602589838286174006250000 = (25821528494593192194520029712147260338460929 : Int) * 6269538680851364833602589838286174006250000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P01U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P01AtanArgument_exact : q11EdgeS001G011082P01U / q11EdgeS001G011082Y = q11EdgeS001G011082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P01U = N3.frac (5076449258464076051327) (2503904686854386802500) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076449258464076051327 : Int) * 1001561874741754721 * (226255211725000000000 : Int) = (5076449258464076051327 : Int) * 2503904686854386802500 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P01U / q11EdgeS001G011082Y) = N3.frac (5076449258464076051327) (226255211725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P01AtanArgument = N3.frac (5076449258464076051327) (226255211725000000000) := rfl
  have hInt10 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076449258464076051327 : Int) * 226255211725000000000 = (5076449258464076051327 : Int) * 226255211725000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P01U / q11EdgeS001G011082Y) = q11EdgeS001G011082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P01LogK : Int := 2
def q11EdgeS001G011082P01LogDown : Rat := ((1132103663123 : Rat) / 1099511627776)
def q11EdgeS001G011082P01LogUp : Rat := ((283025915781 : Rat) / 274877906944)
def q11EdgeS001G011082P01LogY : Rat := ((32592035347 : Rat) / 2231615290899)
theorem q11EdgeS001G011082P01LogK_exact : logRed q11EdgeS001G011082P01LogArgument = q11EdgeS001G011082P01LogK := by
  have hBridge1 : q11EdgeS001G011082P01LogArgument = N3.frac (25821528494593192194520029712147260338460929) (6269538680851364833602589838286174006250000) := rfl
  have hInt2 : (6269538680851364833602589838286174006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1468352742422631575787178668802397782157169 : Int) * 25821528494593192194520029712147260338460929 + (-6047512282583349485306747902300730584911527 : Int) * 6269538680851364833602589838286174006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P01LogArgument.num = (25821528494593192194520029712147260338460929 : Int) ∧ q11EdgeS001G011082P01LogArgument.den = (6269538680851364833602589838286174006250000 : Nat) := N3.canonical hInt2 (1468352742422631575787178668802397782157169) (-6047512282583349485306747902300730584911527) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25821528494593192194520029712147260338460929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25821528494593192194520029712147260338460929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25821528494593192194520029712147260338460929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6269538680851364833602589838286174006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6269538680851364833602589838286174006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6269538680851364833602589838286174006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25821528494593192194520029712147260338460929 : Int) * 1 * (25078154723405459334410359353144696025000000 : Int) = (25821528494593192194520029712147260338460929 : Int) * 6269538680851364833602589838286174006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P01LogArgument / pow2z (2 : Int)) = N3.frac (25821528494593192194520029712147260338460929) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25821528494593192194520029712147260338460929 : Int) * 3 ≤ (4 : Int) * 25078154723405459334410359353144696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22848033409842260754081348276137003084617213 rfl
  have hBridge42 : (q11EdgeS001G011082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt45 : (2 : Int) * 25078154723405459334410359353144696025000000 ≤ (25821528494593192194520029712147260338460929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27308276036968657914739370430152388965382787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25821528494593192194520029712147260338460929 : Int) - (Nat.log2 6269538680851364833602589838286174006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G011082P01LogDown_exact : rdn (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK) = q11EdgeS001G011082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogArgument = N3.frac (25821528494593192194520029712147260338460929) (6269538680851364833602589838286174006250000) := rfl
  have hInt10 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25821528494593192194520029712147260338460929 : Int) * 1 * (25078154723405459334410359353144696025000000 : Int) = (25821528494593192194520029712147260338460929 : Int) * 6269538680851364833602589838286174006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK) = N3.frac (25821528494593192194520029712147260338460929) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25078154723405459334410359353144696025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132103663123 : Int) * 25078154723405459334410359353144696025000000 ≤ (25821528494593192194520029712147260338460929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21842187062354228865023795599183557292163904 rfl
  have hInt18 : (25821528494593192194520029712147260338460929 : Int) * 1099511627776 < ((1132103663123 : Int)+1) * 25078154723405459334410359353144696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3235967661051230469386563753961138732836095 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK)) = N3.frac (1132103663123) 1099511627776 := root129_rdn_cert (1132103663123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P01LogDown = N3.frac (1132103663123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132103663123 : Int) * 1099511627776 = (1132103663123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK)) = q11EdgeS001G011082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P01LogUp_exact : rup (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK) = q11EdgeS001G011082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogArgument = N3.frac (25821528494593192194520029712147260338460929) (6269538680851364833602589838286174006250000) := rfl
  have hInt10 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25821528494593192194520029712147260338460929 : Int) * 1 * (25078154723405459334410359353144696025000000 : Int) = (25821528494593192194520029712147260338460929 : Int) * 6269538680851364833602589838286174006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK) = N3.frac (25821528494593192194520029712147260338460929) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25078154723405459334410359353144696025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132103663124 : Int)-1) * 25078154723405459334410359353144696025000000 < (25821528494593192194520029712147260338460929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21842187062354228865023795599183557292163903 rfl
  have hInt18 : (25821528494593192194520029712147260338460929 : Int) * 1099511627776 ≤ (1132103663124 : Int) * 25078154723405459334410359353144696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3235967661051230469386563753961138732836096 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK)) = N3.frac (1132103663124) 1099511627776 := root129_rup_cert (1132103663124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P01LogUp = N3.frac (283025915781) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132103663124 : Int) * 274877906944 = (283025915781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P01LogArgument / pow2z q11EdgeS001G011082P01LogK)) = q11EdgeS001G011082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P01LogY_exact : logCoordinate q11EdgeS001G011082P01LogDown = q11EdgeS001G011082P01LogY := by
  have hBridge1 : q11EdgeS001G011082P01LogDown = N3.frac (1132103663123) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1132103663123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32592035347 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P01LogDown - (1 : Rat)) = N3.frac (32592035347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1132103663123 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231615290899 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P01LogDown + (1 : Rat)) = N3.frac (2231615290899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32592035347 : Int) * 1099511627776 * (2231615290899 : Int) = (32592035347 : Int) * 1099511627776 * (2231615290899 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P01LogDown - (1 : Rat)) / (q11EdgeS001G011082P01LogDown + (1 : Rat))) = N3.frac (32592035347) (2231615290899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P01LogDown = ((q11EdgeS001G011082P01LogDown - (1 : Rat)) / (q11EdgeS001G011082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P01LogDown = N3.frac (32592035347) (2231615290899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt23 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32592035347 : Int) * 2231615290899 = (32592035347 : Int) * 2231615290899 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P01LogDown = q11EdgeS001G011082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P01LogH0 : Rat := ((131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428 : Rat) / 131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265)
def q11EdgeS001G011082P01LogH1 : Rat := ((8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707 : Rat) / 26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265)
def q11EdgeS001G011082P01LogH2 : Rat := ((1056891389205208516842916971647117863942812523834904835324066975190006738528 : Rat) / 5283651822496992632098861743300916225467923354201811690992704962929400641265)
def q11EdgeS001G011082P01LogH3 : Rat := ((30317929917914857841246372210146141601274969934895 : Rat) / 212190301441810649949426827331366749121951088513653)
def q11EdgeS001G011082P01LogH4 : Rat := ((676428827644803125817332 : Rat) / 6086797208035168034945579)
def q11EdgeS001G011082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P01LogP1 : Rat := ((1062240768060097410409 : Rat) / 4980106806574228392228201)
def q11EdgeS001G011082P01LogP2 : Rat := ((1128355449328905662778946406961867781547281 : Rat) / 24801463804886959084997940856912996650617659696401)
def q11EdgeS001G011082P01LogP3 : Rat := ((1198585159139933076355407892804885476649043300632649303295047929 : Rat) / 123513938707721905685427936856385054621328078409912481088141154977570404601)
def q11EdgeS001G011082P01LogP4 : Rat := ((1273186020030236594715340256556848104948218902779701423102128937222859883406438492961 : Rat) / 615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801)
def q11EdgeS001G011082P01LogP5 : Rat := ((1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049 : Rat) / 3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001)
def q11EdgeS001G011082P01LogP6 : Rat := ((1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041 : Rat) / 15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201)
theorem q11EdgeS001G011082P01LogH6_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 6 0 = q11EdgeS001G011082P01LogH6 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P01LogH5_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 5 1 = q11EdgeS001G011082P01LogH5 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1062240768060097410409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4980106806574228392228201 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH6)) = q11EdgeS001G011082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 5 0 q11EdgeS001G011082P01LogH6 q11EdgeS001G011082P01LogH5 q11EdgeS001G011082P01LogH6_exact hBridge32
theorem q11EdgeS001G011082P01LogH4_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 4 2 = q11EdgeS001G011082P01LogH4 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH4 = N3.frac (676428827644803125817332) (6086797208035168034945579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54781174872316512314510211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1062240768060097410409 : Int) * (1 : Int) * (54781174872316512314510211 : Int) = (1062240768060097410409 : Int) * 4980106806574228392228201 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH5) = N3.frac (1062240768060097410409) (54781174872316512314510211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54781174872316512314510211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6086797208035168034945579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54781174872316512314510211 + (1062240768060097410409 : Int) * 9) * (6086797208035168034945579 : Int) = (676428827644803125817332 : Int) * 9 * 54781174872316512314510211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH5)) = N3.frac (676428827644803125817332) (6086797208035168034945579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6086797208035168034945579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6086797208035168034945579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676428827644803125817332 : Int) * 6086797208035168034945579 = (676428827644803125817332 : Int) * 6086797208035168034945579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH5)) = q11EdgeS001G011082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 4 1 q11EdgeS001G011082P01LogH5 q11EdgeS001G011082P01LogH4 q11EdgeS001G011082P01LogH5_exact hBridge32
theorem q11EdgeS001G011082P01LogH3_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 3 3 = q11EdgeS001G011082P01LogH3 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH3 = N3.frac (30317929917914857841246372210146141601274969934895) (212190301441810649949426827331366749121951088513653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P01LogH4 = N3.frac (676428827644803125817332) (6086797208035168034945579) := rfl
  have hInt19 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6086797208035168034945579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30312900205972949992775261047338107017421584073379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1062240768060097410409 : Int) * (676428827644803125817332 : Int) * (30312900205972949992775261047338107017421584073379 : Int) = (718530277415406924444451829719226264769408788 : Int) * 4980106806574228392228201 * 6086797208035168034945579 := rfl
  have hBridge23 : ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH4) = N3.frac (718530277415406924444451829719226264769408788) (30312900205972949992775261047338107017421584073379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30312900205972949992775261047338107017421584073379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212190301441810649949426827331366749121951088513653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30312900205972949992775261047338107017421584073379 + (718530277415406924444451829719226264769408788 : Int) * 7) * (212190301441810649949426827331366749121951088513653 : Int) = (30317929917914857841246372210146141601274969934895 : Int) * 7 * 30312900205972949992775261047338107017421584073379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH4)) = N3.frac (30317929917914857841246372210146141601274969934895) (212190301441810649949426827331366749121951088513653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212190301441810649949426827331366749121951088513653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212190301441810649949426827331366749121951088513653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30317929917914857841246372210146141601274969934895 : Int) * 212190301441810649949426827331366749121951088513653 = (30317929917914857841246372210146141601274969934895 : Int) * 212190301441810649949426827331366749121951088513653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH4)) = q11EdgeS001G011082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 3 2 q11EdgeS001G011082P01LogH4 q11EdgeS001G011082P01LogH3 q11EdgeS001G011082P01LogH4_exact hBridge32
theorem q11EdgeS001G011082P01LogH2_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 2 4 = q11EdgeS001G011082P01LogH2 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH2 = N3.frac (1056891389205208516842916971647117863942812523834904835324066975190006738528) (5283651822496992632098861743300916225467923354201811690992704962929400641265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P01LogH3 = N3.frac (30317929917914857841246372210146141601274969934895) (212190301441810649949426827331366749121951088513653) := rfl
  have hInt19 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212190301441810649949426827331366749121951088513653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1056730364499398526419772348660183245093584670840362338198540992585880128253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1062240768060097410409 : Int) * (30317929917914857841246372210146141601274969934895 : Int) * (1056730364499398526419772348660183245093584670840362338198540992585880128253 : Int) = (32204941161998084628924597386923769845570598908499425105196520825322055 : Int) * 4980106806574228392228201 * 212190301441810649949426827331366749121951088513653 := rfl
  have hBridge23 : ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH3) = N3.frac (32204941161998084628924597386923769845570598908499425105196520825322055) (1056730364499398526419772348660183245093584670840362338198540992585880128253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1056730364499398526419772348660183245093584670840362338198540992585880128253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5283651822496992632098861743300916225467923354201811690992704962929400641265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1056730364499398526419772348660183245093584670840362338198540992585880128253 + (32204941161998084628924597386923769845570598908499425105196520825322055 : Int) * 5) * (5283651822496992632098861743300916225467923354201811690992704962929400641265 : Int) = (1056891389205208516842916971647117863942812523834904835324066975190006738528 : Int) * 5 * 1056730364499398526419772348660183245093584670840362338198540992585880128253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH3)) = N3.frac (1056891389205208516842916971647117863942812523834904835324066975190006738528) (5283651822496992632098861743300916225467923354201811690992704962929400641265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5283651822496992632098861743300916225467923354201811690992704962929400641265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5283651822496992632098861743300916225467923354201811690992704962929400641265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1056891389205208516842916971647117863942812523834904835324066975190006738528 : Int) * 5283651822496992632098861743300916225467923354201811690992704962929400641265 = (1056891389205208516842916971647117863942812523834904835324066975190006738528 : Int) * 5283651822496992632098861743300916225467923354201811690992704962929400641265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH3)) = q11EdgeS001G011082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 2 3 q11EdgeS001G011082P01LogH3 q11EdgeS001G011082P01LogH2 q11EdgeS001G011082P01LogH3_exact hBridge32
theorem q11EdgeS001G011082P01LogH1_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 1 5 = q11EdgeS001G011082P01LogH1 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH1 = N3.frac (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707) (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P01LogH2 = N3.frac (1056891389205208516842916971647117863942812523834904835324066975190006738528) (5283651822496992632098861743300916225467923354201811690992704962929400641265) := rfl
  have hInt19 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5283651822496992632098861743300916225467923354201811690992704962929400641265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1062240768060097410409 : Int) * (1056891389205208516842916971647117863942812523834904835324066975190006738528 : Int) * (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) = (1122673121025444040106164627879799675010920942389774244632201803057198717382154965224792768537952 : Int) * 4980106806574228392228201 * 5283651822496992632098861743300916225467923354201811690992704962929400641265 := rfl
  have hBridge23 : ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH2) = N3.frac (1122673121025444040106164627879799675010920942389774244632201803057198717382154965224792768537952) (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 + (1122673121025444040106164627879799675010920942389774244632201803057198717382154965224792768537952 : Int) * 3) * (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) = (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707 : Int) * 3 * 26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH2)) = N3.frac (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707) (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707 : Int) * 26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 = (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707 : Int) * 26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH2)) = q11EdgeS001G011082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 1 4 q11EdgeS001G011082P01LogH2 q11EdgeS001G011082P01LogH1 q11EdgeS001G011082P01LogH2_exact hBridge32
theorem q11EdgeS001G011082P01LogH0_exact : hsum (q11EdgeS001G011082P01LogY ^ 2) 0 6 = q11EdgeS001G011082P01LogH0 := by
  have hBridge1 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt2 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge6 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge8 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P01LogH0 = N3.frac (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428) (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P01LogH1 = N3.frac (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707) (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265) := rfl
  have hInt19 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1062240768060097410409 : Int) * (8772172808049558714964588686687056793012420879578042627135864611933868970502111006496165443307642707 : Int) * (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) = (9318159581178464700869102088255140119674841355300174337220180860232535556223980983849235449512446969084501802208914737163 : Int) * 4980106806574228392228201 * 26313150404785599812773447566177530980012229875906958558673697230392435315354186554592821951617314265 := rfl
  have hBridge23 : ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH1) = N3.frac (9318159581178464700869102088255140119674841355300174337220180860232535556223980983849235449512446969084501802208914737163) (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 + (9318159581178464700869102088255140119674841355300174337220180860232535556223980983849235449512446969084501802208914737163 : Int) * 1) * (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) = (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428 : Int) * 1 * 131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH1)) = N3.frac (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428) (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428 : Int) * 131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 = (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428 : Int) * 131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P01LogY ^ 2) * q11EdgeS001G011082P01LogH1)) = q11EdgeS001G011082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 0 5 q11EdgeS001G011082P01LogH1 q11EdgeS001G011082P01LogH0 q11EdgeS001G011082P01LogH1_exact hBridge32
theorem q11EdgeS001G011082P01LogP0_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P01LogP0 := by
  have hBridge1 : q11EdgeS001G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P01LogP1_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P01LogP1 := by
  have hBridge1 : q11EdgeS001G011082P01LogP1 = N3.frac (1062240768060097410409) (4980106806574228392228201) := rfl
  have hBridge2 : q11EdgeS001G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt4 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge8 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge10 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1062240768060097410409 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 1 * 4980106806574228392228201 := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogP0 * (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1062240768060097410409 : Int) * 4980106806574228392228201 = (1062240768060097410409 : Int) * 4980106806574228392228201 := rfl
  have hBridge19 : (q11EdgeS001G011082P01LogP0 * (q11EdgeS001G011082P01LogY ^ 2)) = q11EdgeS001G011082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 0 q11EdgeS001G011082P01LogP0 q11EdgeS001G011082P01LogP1 q11EdgeS001G011082P01LogP0_exact hBridge19
theorem q11EdgeS001G011082P01LogP2_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P01LogP2 := by
  have hBridge1 : q11EdgeS001G011082P01LogP2 = N3.frac (1128355449328905662778946406961867781547281) (24801463804886959084997940856912996650617659696401) := rfl
  have hBridge2 : q11EdgeS001G011082P01LogP1 = N3.frac (1062240768060097410409) (4980106806574228392228201) := rfl
  have hBridge3 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt4 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge8 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge10 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge9.trans hBridge8
  have hInt11 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24801463804886959084997940856912996650617659696401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1062240768060097410409 : Int) * (1062240768060097410409 : Int) * (24801463804886959084997940856912996650617659696401 : Int) = (1128355449328905662778946406961867781547281 : Int) * 4980106806574228392228201 * 4980106806574228392228201 := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogP1 * (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (1128355449328905662778946406961867781547281) (24801463804886959084997940856912996650617659696401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24801463804886959084997940856912996650617659696401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24801463804886959084997940856912996650617659696401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1128355449328905662778946406961867781547281 : Int) * 24801463804886959084997940856912996650617659696401 = (1128355449328905662778946406961867781547281 : Int) * 24801463804886959084997940856912996650617659696401 := rfl
  have hBridge19 : (q11EdgeS001G011082P01LogP1 * (q11EdgeS001G011082P01LogY ^ 2)) = q11EdgeS001G011082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 1 q11EdgeS001G011082P01LogP1 q11EdgeS001G011082P01LogP2 q11EdgeS001G011082P01LogP1_exact hBridge19
theorem q11EdgeS001G011082P01LogP3_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P01LogP3 := by
  have hBridge1 : q11EdgeS001G011082P01LogP3 = N3.frac (1198585159139933076355407892804885476649043300632649303295047929) (123513938707721905685427936856385054621328078409912481088141154977570404601) := rfl
  have hBridge2 : q11EdgeS001G011082P01LogP2 = N3.frac (1128355449328905662778946406961867781547281) (24801463804886959084997940856912996650617659696401) := rfl
  have hBridge3 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt4 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge8 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge10 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge9.trans hBridge8
  have hInt11 : (24801463804886959084997940856912996650617659696401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123513938707721905685427936856385054621328078409912481088141154977570404601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1128355449328905662778946406961867781547281 : Int) * (1062240768060097410409 : Int) * (123513938707721905685427936856385054621328078409912481088141154977570404601 : Int) = (1198585159139933076355407892804885476649043300632649303295047929 : Int) * 24801463804886959084997940856912996650617659696401 * 4980106806574228392228201 := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogP2 * (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (1198585159139933076355407892804885476649043300632649303295047929) (123513938707721905685427936856385054621328078409912481088141154977570404601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123513938707721905685427936856385054621328078409912481088141154977570404601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123513938707721905685427936856385054621328078409912481088141154977570404601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1198585159139933076355407892804885476649043300632649303295047929 : Int) * 123513938707721905685427936856385054621328078409912481088141154977570404601 = (1198585159139933076355407892804885476649043300632649303295047929 : Int) * 123513938707721905685427936856385054621328078409912481088141154977570404601 := rfl
  have hBridge19 : (q11EdgeS001G011082P01LogP2 * (q11EdgeS001G011082P01LogY ^ 2)) = q11EdgeS001G011082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 2 q11EdgeS001G011082P01LogP2 q11EdgeS001G011082P01LogP3 q11EdgeS001G011082P01LogP2_exact hBridge19
theorem q11EdgeS001G011082P01LogP4_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P01LogP4 := by
  have hBridge1 : q11EdgeS001G011082P01LogP4 = N3.frac (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961) (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801) := rfl
  have hBridge2 : q11EdgeS001G011082P01LogP3 = N3.frac (1198585159139933076355407892804885476649043300632649303295047929) (123513938707721905685427936856385054621328078409912481088141154977570404601) := rfl
  have hBridge3 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt4 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge8 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge10 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge9.trans hBridge8
  have hInt11 : (123513938707721905685427936856385054621328078409912481088141154977570404601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1198585159139933076355407892804885476649043300632649303295047929 : Int) * (1062240768060097410409 : Int) * (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 : Int) = (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961 : Int) * 123513938707721905685427936856385054621328078409912481088141154977570404601 * 4980106806574228392228201 := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogP3 * (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961) (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961 : Int) * 615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 = (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961 : Int) * 615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 := rfl
  have hBridge19 : (q11EdgeS001G011082P01LogP3 * (q11EdgeS001G011082P01LogY ^ 2)) = q11EdgeS001G011082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 3 q11EdgeS001G011082P01LogP3 q11EdgeS001G011082P01LogP4 q11EdgeS001G011082P01LogP3_exact hBridge19
theorem q11EdgeS001G011082P01LogP5_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P01LogP5 := by
  have hBridge1 : q11EdgeS001G011082P01LogP5 = N3.frac (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049) (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001) := rfl
  have hBridge2 : q11EdgeS001G011082P01LogP4 = N3.frac (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961) (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801) := rfl
  have hBridge3 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt4 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge8 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge10 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge9.trans hBridge8
  have hInt11 : (615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1273186020030236594715340256556848104948218902779701423102128937222859883406438492961 : Int) * (1062240768060097410409 : Int) * (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 : Int) = (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049 : Int) * 615112606865117917701197475572981243688597581514708122150813701489693293086201763613858175492352801 * 4980106806574228392228201 := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogP4 * (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049) (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049 : Int) * 3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 = (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049 : Int) * 3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 := rfl
  have hBridge19 : (q11EdgeS001G011082P01LogP4 * (q11EdgeS001G011082P01LogY ^ 2)) = q11EdgeS001G011082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 4 q11EdgeS001G011082P01LogP4 q11EdgeS001G011082P01LogP5 q11EdgeS001G011082P01LogP4_exact hBridge19
theorem q11EdgeS001G011082P01LogP6_exact : (q11EdgeS001G011082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P01LogP6 := by
  have hBridge1 : q11EdgeS001G011082P01LogP6 = N3.frac (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041) (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201) := rfl
  have hBridge2 : q11EdgeS001G011082P01LogP5 = N3.frac (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049) (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001) := rfl
  have hBridge3 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hInt4 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge8 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge10 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge9.trans hBridge8
  have hInt11 : (3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1352430095800297086364886198728241770585916901323374389580621772049284466367962888017433857112492674631049 : Int) * (1062240768060097410409 : Int) * (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 : Int) = (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041 : Int) * 3063326480258591189215735557222196378213992623629231138986008099258113149232078569418302110971322802900737212720456393541001 * 4980106806574228392228201 := rfl
  have hBridge15 : (q11EdgeS001G011082P01LogP5 * (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041) (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041 : Int) * 15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 = (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041 : Int) * 15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 := rfl
  have hBridge19 : (q11EdgeS001G011082P01LogP5 * (q11EdgeS001G011082P01LogY ^ 2)) = q11EdgeS001G011082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01LogY ^ 2) 5 q11EdgeS001G011082P01LogP5 q11EdgeS001G011082P01LogP6 q11EdgeS001G011082P01LogP5_exact hBridge19
def q11EdgeS001G011082P01LogPositive : QI := ⟨((1556365092261 : Rat) / 1099511627776), ((1556365092263 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P01LogPositive_exact : logPos q11EdgeS001G011082P01LogArgument q11EdgeS001G011082P01LogK = q11EdgeS001G011082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P01LogArgument q11EdgeS001G011082P01LogK q11EdgeS001G011082P01LogDown q11EdgeS001G011082P01LogUp q11EdgeS001G011082P01LogY q11EdgeS001G011082P01LogH0 q11EdgeS001G011082P01LogP6 q11EdgeS001G011082P01LogPositive
    q11EdgeS001G011082P01LogDown_exact q11EdgeS001G011082P01LogUp_exact q11EdgeS001G011082P01LogY_exact q11EdgeS001G011082P01LogH0_exact q11EdgeS001G011082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01LogDown = N3.frac (1132103663123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P01LogUp = N3.frac (283025915781) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G011082P01LogY = N3.frac (32592035347) (2231615290899) := rfl
  have hBridge7 : q11EdgeS001G011082P01LogH0 = N3.frac (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428) (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265) := rfl
  have hBridge8 : q11EdgeS001G011082P01LogP6 = N3.frac (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041) (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1132103663123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132103663122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231615290899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231615290898 rfl
  have hInt15 : (0 : Int) * 2231615290899 ≤ (32592035347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32592035347 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G011082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32592035347 : Int) * (131051617592865357114485112383259989097051581518827965564294233315790628363817362783877883982556099015500620823732843527324428 : Int) * (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) = (4271238952868194774087076708500476975741939758343892999683576453336513172884876263704470316491033510523628134787545092727377917712556516 : Int) * 2231615290899 * 131042299433284178649784243281171733956931906677472665389957013134930395828261138802894034747106586568531536321930634612587265 := rfl
  have hBridge21 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0) = N3.frac (4271238952868194774087076708500476975741939758343892999683576453336513172884876263704470316491033510523628134787545092727377917712556516) (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4271238952868194774087076708500476975741939758343892999683576453336513172884876263704470316491033510523628134787545092727377917712556516 : Int) * (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) = (8542477905736389548174153417000953951483879516687785999367152906673026345769752527408940632982067021047256269575090185454755835425113032 : Int) * 1 * 292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) = N3.frac (8542477905736389548174153417000953951483879516687785999367152906673026345769752527408940632982067021047256269575090185454755835425113032) (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34044837895011422835220059017363173336300835069071795352800371626425008156410386058072667328880063248280917195061285083051919482003070745479815471049455613601699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32592035347 : Int) * (1436606383710498698165192685273085645488415258791800100354051254974539345433421762313240961058841111952360942353940254407189041 : Int) * (34044837895011422835220059017363173336300835069071795352800371626425008156410386058072667328880063248280917195061285083051919482003070745479815471049455613601699 : Int) = (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * 2231615290899 * 15255693055094883661013883179708672975503200672233437667682636805727530961692476897983222994315093519722052146735004761119534273201995059762841969201 := rfl
  have hBridge31 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) = N3.frac (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227) (34044837895011422835220059017363173336300835069071795352800371626425008156410386058072667328880063248280917195061285083051919482003070745479815471049455613601699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231615290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32592035347 : Int) * (32592035347 : Int) * (4980106806574228392228201 : Int) = (1062240768060097410409 : Int) * 2231615290899 * 2231615290899 := rfl
  have hBridge36 : (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) = N3.frac (1062240768060097410409) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G011082P01LogY ^ 2) = (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogY) := pow_two q11EdgeS001G011082P01LogY
  have hBridge38 : (q11EdgeS001G011082P01LogY ^ 2) = N3.frac (1062240768060097410409) (4980106806574228392228201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4980106806574228392228201 - (1062240768060097410409 : Int) * 1) * (4980106806574228392228201 : Int) = (4979044565806168294817792 : Int) * 1 * 4980106806574228392228201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2)) = N3.frac (4979044565806168294817792) (4980106806574228392228201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34044837895011422835220059017363173336300835069071795352800371626425008156410386058072667328880063248280917195061285083051919482003070745479815471049455613601699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4980106806574228392228201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34037576240561293639417279919101756749021921243774580519138206005112805268202043169827502640501548276419982178719368366321580994603618629995864472865167804203008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4979044565806168294817792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * 4980106806574228392228201 * (34037576240561293639417279919101756749021921243774580519138206005112805268202043169827502640501548276419982178719368366321580994603618629995864472865167804203008 : Int) = (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * 34044837895011422835220059017363173336300835069071795352800371626425008156410386058072667328880063248280917195061285083051919482003070745479815471049455613601699 * (4979044565806168294817792 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))) = N3.frac (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227) (34037576240561293639417279919101756749021921243774580519138206005112805268202043169827502640501548276419982178719368366321580994603618629995864472865167804203008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34037576240561293639417279919101756749021921243774580519138206005112805268202043169827502640501548276419982178719368366321580994603618629995864472865167804203008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * (17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 : Int) = (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * 1 * 34037576240561293639417279919101756749021921243774580519138206005112805268202043169827502640501548276419982178719368366321580994603618629995864472865167804203008 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2)))) = N3.frac (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227) (17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G011082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G011082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G011082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G011082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283025915781 : Int) * 1099511627776 - (1132103663123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G011082P01LogUp - q11EdgeS001G011082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132103663123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132103663123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1132103663123 : Int) = (1 : Int) * 1099511627776 * (1132103663123 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G011082P01LogUp - q11EdgeS001G011082P01LogDown) / q11EdgeS001G011082P01LogDown) = N3.frac (1) (1132103663123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8542477905736389548174153417000953951483879516687785999367152906673026345769752527408940632982067021047256269575090185454755835425113032 : Int) * 17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 - (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * 292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235) * (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) = (191400201877842123972036688960917346586687074066963051597095286545925941831315994376737200829147361403081171592183372133455964915270877822281826426742871033586653 : Int) * 292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 * 17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) = N3.frac (191400201877842123972036688960917346586687074066963051597095286545925941831315994376737200829147361403081171592183372133455964915270877822281826426742871033586653) (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G011082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((191400201877842123972036688960917346586687074066963051597095286545925941831315994376737200829147361403081171592183372133455964915270877822281826426742871033586653 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040) * (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 : Int) = (884506650305743299224937176659788427730316060095484017239448803681855146108379777607524154851559287293228463018320159336575747063481956577532273347237608823032211094375144790861 : Int) * 6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogK : Rat) * L2.lo)) = N3.frac (884506650305743299224937176659788427730316060095484017239448803681855146108379777607524154851559287293228463018320159336575747063481956577532273347237608823032211094375144790861) (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8542477905736389548174153417000953951483879516687785999367152906673026345769752527408940632982067021047256269575090185454755835425113032 : Int) * 17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 + (46821926037618418585597444043486253705516741193556501384497385716779895931408325112472181888958000067608132013301850156365277755183032227 : Int) * 292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235) * (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) = (191400201877842123972072741843966312768997984098876536012448534436644980337382057363739121349014545813417775172237869793508023176921120246902227690614361968401443 : Int) * 292435999169882335180472549113498645323874833257582882744329809140212859224402197314957387975236079083692430628320617674268607549997801235 * 17018788120280646819708639959550878374510960621887290259569103002556402634101021584913751320250774138209991089359684183160790497301809314997932236432583902101504 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) = N3.frac (191400201877842123972072741843966312768997984098876536012448534436644980337382057363739121349014545813417775172237869793508023176921120246902227690614361968401443) (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132103663123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((191400201877842123972072741843966312768997984098876536012448534436644980337382057363739121349014545813417775172237869793508023176921120246902227690614361968401443 : Int) * 1132103663123 + (1 : Int) * 6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040) * (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) = (191400201883629786038489151443922362026681990122176177167801594086471127326057244553308214091959584629102896993879371350368168871037743223578217793954445524261923 : Int) * 6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 * 1132103663123 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogUp - q11EdgeS001G011082P01LogDown) / q11EdgeS001G011082P01LogDown)) = N3.frac (191400201883629786038489151443922362026681990122176177167801594086471127326057244553308214091959584629102896993879371350368168871037743223578217793954445524261923) (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G011082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((191400201883629786038489151443922362026681990122176177167801594086471127326057244553308214091959584629102896993879371350368168871037743223578217793954445524261923 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040) * (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 : Int) = (884506650306295253692668359648491307968960714257325152447490924350209027848435763963166420485244400231766567449309338499872818243308103868937970220915240932027999460888691696819 : Int) * 6552233426308049025587826384427088174186719839426606749934104655984215014128893310191794258296548043210846569403478410516904341461196586274203911026544802309079040 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogUp - q11EdgeS001G011082P01LogDown) / q11EdgeS001G011082P01LogDown)) + ((q11EdgeS001G011082P01LogK : Rat) * L2.hi)) = N3.frac (884506650306295253692668359648491307968960714257325152447490924350209027848435763963166420485244400231766567449309338499872818243308103868937970220915240932027999460888691696819) (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556365092261 : Int) * 624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 ≤ (884506650305743299224937176659788427730316060095484017239448803681855146108379777607524154851559287293228463018320159336575747063481956577532273347237608823032211094375144790861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101398218799156695653653986007748046456975352201628810735988960387016450989675890525314782080371294732069114488246915584270381770272209891819177826430254312861806595265198555136 rfl
  have hInt114 : (884506650305743299224937176659788427730316060095484017239448803681855146108379777607524154851559287293228463018320159336575747063481956577532273347237608823032211094375144790861 : Int) * 1099511627776 < ((1556365092261 : Int)+1) * 624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523471454577694293267304188166283037049295994789586585185155969115872706699313110767085030455539125038252404352874606414793524085020738475700573820235776791138193404734801444863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogK : Rat) * L2.lo))) = N3.frac (1556365092261) 1099511627776 := root129_rdn_cert (1556365092261 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556365092263 : Int)-1) * 624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 < (884506650306295253692668359648491307968960714257325152447490924350209027848435763963166420485244400231766567449309338499872818243308103868937970220915240932027999460888691696819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83408900695654380235520281845484000477223522920509916847633593301288152566160418070617634014890719680138235325989841569190496975190446301226953823007342802575855120474171244543 rfl
  have hInt118 : (884506650306295253692668359648491307968960714257325152447490924350209027848435763963166420485244400231766567449309338499872818243308103868937970220915240932027999460888691696819 : Int) * 1099511627776 ≤ (1556365092263 : Int) * 624869673376850988920958174174031083506271346991215395921144929502889157688989001292399812535910419770321518841121521999063905855292948367519751646666031104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541460772681196608685437892328547083029047824070705479073511336201601005122828583221782178521019700090183283515131680429873408880102502066292797823658688301424144879525828755456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogUp - q11EdgeS001G011082P01LogDown) / q11EdgeS001G011082P01LogDown)) + ((q11EdgeS001G011082P01LogK : Rat) * L2.hi))) = N3.frac (1556365092263) 1099511627776 := root129_rup_cert (1556365092263 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G011082P01LogPositive.lo = N3.frac (1556365092261) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G011082P01LogPositive.hi = N3.frac (1556365092263) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556365092261 : Int) * 1099511627776 = (1556365092261 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogK : Rat) * L2.lo))) = q11EdgeS001G011082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556365092263 : Int) * 1099511627776 = (1556365092263 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P01LogY * q11EdgeS001G011082P01LogP6) / ((1 : Rat) - (q11EdgeS001G011082P01LogY ^ 2))))) + ((q11EdgeS001G011082P01LogUp - q11EdgeS001G011082P01LogDown) / q11EdgeS001G011082P01LogDown)) + ((q11EdgeS001G011082P01LogK : Rat) * L2.hi))) = q11EdgeS001G011082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G011082P01LogValue : QI := ⟨((1556365092261 : Rat) / 1099511627776), ((1556365092263 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P01LogValue_exact : logI q11EdgeS001G011082P01LogArgument = q11EdgeS001G011082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P01LogArgument q11EdgeS001G011082P01LogK q11EdgeS001G011082P01LogPositive q11EdgeS001G011082P01LogValue q11EdgeS001G011082P01LogK_exact q11EdgeS001G011082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01LogArgument = N3.frac (25821528494593192194520029712147260338460929) (6269538680851364833602589838286174006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6269538680851364833602589838286174006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6269538680851364833602589838286174006249999 rfl
  have hInt7 : (0 : Int) * 6269538680851364833602589838286174006250000 < (25821528494593192194520029712147260338460929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25821528494593192194520029712147260338460928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P01LogPositive.lo = N3.frac (1556365092261) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082P01LogPositive.hi = N3.frac (1556365092263) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082P01LogValue.lo = N3.frac (1556365092261) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082P01LogValue.hi = N3.frac (1556365092263) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1556365092261 : Int) * 1099511627776 = (1556365092261 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082P01LogPositive.lo = q11EdgeS001G011082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1556365092263 : Int) * 1099511627776 = (1556365092263 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082P01LogPositive.hi = q11EdgeS001G011082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P01AtanMagnitude : Rat := ((5076449258464076051327 : Rat) / 226255211725000000000)
def q11EdgeS001G011082P01AtanReduced : Rat := ((226255211725000000000 : Rat) / 5076449258464076051327)
def q11EdgeS001G011082P01AtanRatio : Rat := ((226255211725000000000 : Rat) / 5076449258464076051327)
def q11EdgeS001G011082P01AtanDown : Rat := ((24502385769 : Rat) / 549755813888)
def q11EdgeS001G011082P01AtanUp : Rat := ((49004771539 : Rat) / 1099511627776)
def q11EdgeS001G011082P01AtanIndex : Nat := 0
theorem q11EdgeS001G011082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P01AtanArgument = q11EdgeS001G011082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P01AtanArgument = N3.frac (5076449258464076051327) (226255211725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt5 : (0 : Int) * 226255211725000000000 ≤ (5076449258464076051327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076449258464076051327 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P01AtanMagnitude = N3.frac (5076449258464076051327) (226255211725000000000) := rfl
  have hInt8 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076449258464076051327 : Int) * 226255211725000000000 = (5076449258464076051327 : Int) * 226255211725000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P01AtanArgument = q11EdgeS001G011082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P01AtanMagnitude = q11EdgeS001G011082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P01AtanMagnitude = N3.frac (5076449258464076051327) (226255211725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt5 : (1 : Int) * 226255211725000000000 < (5076449258464076051327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4850194046739076051326 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 226255211725000000000 * (5076449258464076051327 : Int) = (226255211725000000000 : Int) * 1 * (5076449258464076051327 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P01AtanMagnitude) = N3.frac (226255211725000000000) (5076449258464076051327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P01AtanReduced = N3.frac (226255211725000000000) (5076449258464076051327) := rfl
  have hInt14 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (226255211725000000000 : Int) * 5076449258464076051327 = (226255211725000000000 : Int) * 5076449258464076051327 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P01AtanMagnitude) = q11EdgeS001G011082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P01AtanIndex_exact : atIdx q11EdgeS001G011082P01AtanReduced = q11EdgeS001G011082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P01AtanReduced = N3.frac (226255211725000000000) (5076449258464076051327) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5076449258464076051327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5076449258464076051326 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (226255211725000000000 : Int) * 8 < (1 : Int) * 5076449258464076051327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3266407564664076051326 rfl
  have hBridge13 : q11EdgeS001G011082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P01AtanIndex]
theorem q11EdgeS001G011082P01AtanRatio_exact : (q11EdgeS001G011082P01AtanReduced - (q11EdgeS001G011082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P01AtanReduced * ((q11EdgeS001G011082P01AtanIndex : Rat) / 4)) = q11EdgeS001G011082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P01AtanReduced = N3.frac (226255211725000000000) (5076449258464076051327) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((226255211725000000000 : Int) * 1 - (0 : Int) * 5076449258464076051327) * (5076449258464076051327 : Int) = (226255211725000000000 : Int) * 5076449258464076051327 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P01AtanReduced - ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (226255211725000000000) (5076449258464076051327) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226255211725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5076449258464076051327 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P01AtanReduced * ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P01AtanReduced * ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (226255211725000000000 : Int) * 1 * (5076449258464076051327 : Int) = (226255211725000000000 : Int) * 5076449258464076051327 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P01AtanReduced - ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P01AtanReduced * ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (226255211725000000000) (5076449258464076051327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P01AtanRatio = N3.frac (226255211725000000000) (5076449258464076051327) := rfl
  have hInt35 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5076449258464076051327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (226255211725000000000 : Int) * 5076449258464076051327 = (226255211725000000000 : Int) * 5076449258464076051327 := rfl
  have hBridge38 : ((q11EdgeS001G011082P01AtanReduced - ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P01AtanReduced * ((q11EdgeS001G011082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P01AtanDown_exact : rdn q11EdgeS001G011082P01AtanRatio = q11EdgeS001G011082P01AtanDown := by
  have hBridge1 : q11EdgeS001G011082P01AtanRatio = N3.frac (226255211725000000000) (5076449258464076051327) := rfl
  have hInt2 : 0 < (5076449258464076051327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49004771538 : Int) * 5076449258464076051327 ≤ (226255211725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1276711198063203269074 rfl
  have hInt4 : (226255211725000000000 : Int) * 1099511627776 < ((49004771538 : Int)+1) * 5076449258464076051327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3799738060400872782252 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P01AtanRatio) = N3.frac (49004771538) 1099511627776 := root129_rdn_cert (49004771538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49004771538 : Int) * 549755813888 = (24502385769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P01AtanRatio) = q11EdgeS001G011082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P01AtanUp_exact : rup q11EdgeS001G011082P01AtanRatio = q11EdgeS001G011082P01AtanUp := by
  have hBridge1 : q11EdgeS001G011082P01AtanRatio = N3.frac (226255211725000000000) (5076449258464076051327) := rfl
  have hInt2 : 0 < (5076449258464076051327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49004771539 : Int)-1) * 5076449258464076051327 < (226255211725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276711198063203269073 rfl
  have hInt4 : (226255211725000000000 : Int) * 1099511627776 ≤ (49004771539 : Int) * 5076449258464076051327 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3799738060400872782253 rfl
  have hBridge5 : (rup q11EdgeS001G011082P01AtanRatio) = N3.frac (49004771539) 1099511627776 := root129_rup_cert (49004771539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P01AtanUp = N3.frac (49004771539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49004771539 : Int) * 1099511627776 = (49004771539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P01AtanRatio) = q11EdgeS001G011082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P01AtanH0 : Rat := ((970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G011082P01AtanH1 : Rat := ((3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G011082P01AtanH2 : Rat := ((2122726336853851784529745896130523667887928942487402723526607182466606413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G011082P01AtanH3 : Rat := ((1003232495209868065384264284881375103642429231591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G011082P01AtanH4 : Rat := ((3319142701764874186949735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G011082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P01AtanP1 : Rat := ((600366908372893721361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G011082P01AtanP2 : Rat := ((360440424669226565151283971006455107692321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G011082P01AtanP3 : Rat := ((216396503411276446955183991280009098941912447773643594693368881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G011082P01AtanP4 : Rat := ((129917299735732390238249032812126501042477614546964069064625602588701461746002367041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G011082P01AtanP5 : Rat := ((77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G011082P01AtanP6 : Rat := ((46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G011082P01AtanH6_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 6 0 = q11EdgeS001G011082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P01AtanH5_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 5 1 = q11EdgeS001G011082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-600366908372893721361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH6)) = q11EdgeS001G011082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P01AtanDown ^ 2) 5 0 q11EdgeS001G011082P01AtanH6 q11EdgeS001G011082P01AtanH5 q11EdgeS001G011082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2fb4e85eb11a24c : q11EdgeS001G011082P01AtanH4 = N3.frac (3319142701764874186949735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanH4_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 4 2 = q11EdgeS001G011082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH4 = N3.frac (3319142701764874186949735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b2fb4e85eb11a24c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-600366908372893721361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-600366908372893721361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH5) = N3.frac (-600366908372893721361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-600366908372893721361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319142701764874186949735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH5)) = N3.frac (3319142701764874186949735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319142701764874186949735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319142701764874186949735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH5)) = q11EdgeS001G011082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P01AtanDown ^ 2) 4 1 q11EdgeS001G011082P01AtanH5 q11EdgeS001G011082P01AtanH4 q11EdgeS001G011082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9c6259823a2970f : q11EdgeS001G011082P01AtanH3 = N3.frac (1003232495209868065384264284881375103642429231591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanH3_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 3 3 = q11EdgeS001G011082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH3 = N3.frac (1003232495209868065384264284881375103642429231591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9c6259823a2970f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P01AtanH4 = N3.frac (3319142701764874186949735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b2fb4e85eb11a24c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-600366908372893721361 : Int) * (3319142701764874186949735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-221411493589670125824148230152781767289198815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH4) = N3.frac (-221411493589670125824148230152781767289198815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-221411493589670125824148230152781767289198815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003232495209868065384264284881375103642429231591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH4)) = N3.frac (1003232495209868065384264284881375103642429231591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003232495209868065384264284881375103642429231591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003232495209868065384264284881375103642429231591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH4)) = q11EdgeS001G011082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P01AtanDown ^ 2) 3 2 q11EdgeS001G011082P01AtanH4 q11EdgeS001G011082P01AtanH3 q11EdgeS001G011082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa55695affe6b69f : q11EdgeS001G011082P01AtanH2 = N3.frac (2122726336853851784529745896130523667887928942487402723526607182466606413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanH2_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 2 4 = q11EdgeS001G011082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH2 = N3.frac (2122726336853851784529745896130523667887928942487402723526607182466606413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa55695affe6b69f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P01AtanH3 = N3.frac (1003232495209868065384264284881375103642429231591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9c6259823a2970f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-600366908372893721361 : Int) * (1003232495209868065384264284881375103642429231591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-602307591528372400031781890160034293402524188215267092690055692715351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH3) = N3.frac (-602307591528372400031781890160034293402524188215267092690055692715351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-602307591528372400031781890160034293402524188215267092690055692715351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122726336853851784529745896130523667887928942487402723526607182466606413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH3)) = N3.frac (2122726336853851784529745896130523667887928942487402723526607182466606413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122726336853851784529745896130523667887928942487402723526607182466606413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122726336853851784529745896130523667887928942487402723526607182466606413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH3)) = q11EdgeS001G011082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P01AtanDown ^ 2) 2 3 q11EdgeS001G011082P01AtanH3 q11EdgeS001G011082P01AtanH2 q11EdgeS001G011082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_177045aa84f76bb5 : q11EdgeS001G011082P01AtanH1 = N3.frac (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanH1_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 1 5 = q11EdgeS001G011082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH1 = N3.frac (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_177045aa84f76bb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P01AtanH2 = N3.frac (2122726336853851784529745896130523667887928942487402723526607182466606413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa55695affe6b69f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-600366908372893721361 : Int) * (2122726336853851784529745896130523667887928942487402723526607182466606413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1274414648178664766948842210405599335518523530425288880529712955307391483394185020456477688093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH2) = N3.frac (-1274414648178664766948842210405599335518523530425288880529712955307391483394185020456477688093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1274414648178664766948842210405599335518523530425288880529712955307391483394185020456477688093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH2)) = N3.frac (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH2)) = q11EdgeS001G011082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P01AtanDown ^ 2) 1 4 q11EdgeS001G011082P01AtanH2 q11EdgeS001G011082P01AtanH1 q11EdgeS001G011082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6ae2fdf2bc92d0b : q11EdgeS001G011082P01AtanH0 = N3.frac (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanH0_exact : hsum (-q11EdgeS001G011082P01AtanDown ^ 2) 0 6 = q11EdgeS001G011082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge8 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (-600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P01AtanH0 = N3.frac (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a6ae2fdf2bc92d0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P01AtanH1 = N3.frac (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_177045aa84f76bb5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-600366908372893721361 : Int) * (3208501009295895184301041586162836186845168027484158963161578904147962960024608897121600892992681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-642092610487428576745925762639937296259807304544017785261235664443981788104222758201783639974106172308736522075452947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH1) = N3.frac (-642092610487428576745925762639937296259807304544017785261235664443981788104222758201783639974106172308736522075452947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-642092610487428576745925762639937296259807304544017785261235664443981788104222758201783639974106172308736522075452947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH1)) = N3.frac (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P01AtanDown ^ 2)) * q11EdgeS001G011082P01AtanH1)) = q11EdgeS001G011082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P01AtanDown ^ 2) 0 5 q11EdgeS001G011082P01AtanH1 q11EdgeS001G011082P01AtanH0 q11EdgeS001G011082P01AtanH1_exact hBridge33
theorem q11EdgeS001G011082P01AtanP0_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1957af935344b6ae : q11EdgeS001G011082P01AtanP1 = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanP1_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP1 = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1957af935344b6ae
  have hBridge2 : q11EdgeS001G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge10 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (600366908372893721361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01AtanP0 * (q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (600366908372893721361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (600366908372893721361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P01AtanP0 * (q11EdgeS001G011082P01AtanDown ^ 2)) = q11EdgeS001G011082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01AtanDown ^ 2) 0 q11EdgeS001G011082P01AtanP0 q11EdgeS001G011082P01AtanP1 q11EdgeS001G011082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d16497598ba9183 : q11EdgeS001G011082P01AtanP2 = N3.frac (360440424669226565151283971006455107692321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanP2_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP2 = N3.frac (360440424669226565151283971006455107692321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d16497598ba9183
  have hBridge2 : q11EdgeS001G011082P01AtanP1 = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1957af935344b6ae
  have hBridge3 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge10 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (600366908372893721361 : Int) * (600366908372893721361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (360440424669226565151283971006455107692321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01AtanP1 * (q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (360440424669226565151283971006455107692321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360440424669226565151283971006455107692321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (360440424669226565151283971006455107692321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P01AtanP1 * (q11EdgeS001G011082P01AtanDown ^ 2)) = q11EdgeS001G011082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01AtanDown ^ 2) 1 q11EdgeS001G011082P01AtanP1 q11EdgeS001G011082P01AtanP2 q11EdgeS001G011082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae8b90b69111584f : q11EdgeS001G011082P01AtanP3 = N3.frac (216396503411276446955183991280009098941912447773643594693368881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanP3_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP3 = N3.frac (216396503411276446955183991280009098941912447773643594693368881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae8b90b69111584f
  have hBridge2 : q11EdgeS001G011082P01AtanP2 = N3.frac (360440424669226565151283971006455107692321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d16497598ba9183
  have hBridge3 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge10 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360440424669226565151283971006455107692321 : Int) * (600366908372893721361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (216396503411276446955183991280009098941912447773643594693368881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01AtanP2 * (q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (216396503411276446955183991280009098941912447773643594693368881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216396503411276446955183991280009098941912447773643594693368881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (216396503411276446955183991280009098941912447773643594693368881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P01AtanP2 * (q11EdgeS001G011082P01AtanDown ^ 2)) = q11EdgeS001G011082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01AtanDown ^ 2) 2 q11EdgeS001G011082P01AtanP2 q11EdgeS001G011082P01AtanP3 q11EdgeS001G011082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e58f52ee385ec18f : q11EdgeS001G011082P01AtanP4 = N3.frac (129917299735732390238249032812126501042477614546964069064625602588701461746002367041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanP4_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP4 = N3.frac (129917299735732390238249032812126501042477614546964069064625602588701461746002367041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e58f52ee385ec18f
  have hBridge2 : q11EdgeS001G011082P01AtanP3 = N3.frac (216396503411276446955183991280009098941912447773643594693368881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae8b90b69111584f
  have hBridge3 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge10 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216396503411276446955183991280009098941912447773643594693368881 : Int) * (600366908372893721361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (129917299735732390238249032812126501042477614546964069064625602588701461746002367041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01AtanP3 * (q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (129917299735732390238249032812126501042477614546964069064625602588701461746002367041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129917299735732390238249032812126501042477614546964069064625602588701461746002367041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (129917299735732390238249032812126501042477614546964069064625602588701461746002367041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P01AtanP3 * (q11EdgeS001G011082P01AtanDown ^ 2)) = q11EdgeS001G011082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01AtanDown ^ 2) 3 q11EdgeS001G011082P01AtanP3 q11EdgeS001G011082P01AtanP4 q11EdgeS001G011082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0159a21974aa26ed : q11EdgeS001G011082P01AtanP5 = N3.frac (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanP5_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP5 = N3.frac (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0159a21974aa26ed
  have hBridge2 : q11EdgeS001G011082P01AtanP4 = N3.frac (129917299735732390238249032812126501042477614546964069064625602588701461746002367041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e58f52ee385ec18f
  have hBridge3 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge10 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129917299735732390238249032812126501042477614546964069064625602588701461746002367041 : Int) * (600366908372893721361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01AtanP4 * (q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P01AtanP4 * (q11EdgeS001G011082P01AtanDown ^ 2)) = q11EdgeS001G011082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01AtanDown ^ 2) 4 q11EdgeS001G011082P01AtanP4 q11EdgeS001G011082P01AtanP5 q11EdgeS001G011082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fff3dd1f921a9237 : q11EdgeS001G011082P01AtanP6 = N3.frac (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanP6_exact : (q11EdgeS001G011082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P01AtanP6 = N3.frac (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fff3dd1f921a9237
  have hBridge2 : q11EdgeS001G011082P01AtanP5 = N3.frac (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0159a21974aa26ed
  have hBridge3 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24502385769 : Int) * (24502385769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (600366908372893721361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P01AtanDown ^ 2) = (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanDown) := pow_two q11EdgeS001G011082P01AtanDown
  have hBridge10 : (q11EdgeS001G011082P01AtanDown ^ 2) = N3.frac (600366908372893721361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77998047586496217610416668024171083581703907846394162555383305022078751677025685624213486439033104062801 : Int) * (600366908372893721361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P01AtanP5 * (q11EdgeS001G011082P01AtanDown ^ 2)) = N3.frac (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P01AtanP5 * (q11EdgeS001G011082P01AtanDown ^ 2)) = q11EdgeS001G011082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P01AtanDown ^ 2) 5 q11EdgeS001G011082P01AtanP5 q11EdgeS001G011082P01AtanP6 q11EdgeS001G011082P01AtanP5_exact hBridge19
def q11EdgeS001G011082P01AtanSeries : QI := ⟨((93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Rat) / (5005 * 2 ^ 507)), ((93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G011082P01AtanShifted : QI := ⟨((93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Rat) / (5005 * 2 ^ 507)), ((93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G011082P01AtanPositive : QI := ⟨((61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G011082P01AtanValue : QI := ⟨((209767058061 : Rat) / 137438953472), ((839068232245 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dfdd73404f1d3a5b : q11EdgeS001G011082P01AtanSeries.lo = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30f53c9099f842f2 : q11EdgeS001G011082P01AtanSeries.hi = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanSeries_exact : atser q11EdgeS001G011082P01AtanRatio = q11EdgeS001G011082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P01AtanRatio q11EdgeS001G011082P01AtanDown q11EdgeS001G011082P01AtanUp q11EdgeS001G011082P01AtanH0 q11EdgeS001G011082P01AtanP6 q11EdgeS001G011082P01AtanSeries
    q11EdgeS001G011082P01AtanDown_exact q11EdgeS001G011082P01AtanUp_exact q11EdgeS001G011082P01AtanH0_exact q11EdgeS001G011082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01AtanDown = N3.frac (24502385769) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G011082P01AtanUp = N3.frac (49004771539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082P01AtanH0 = N3.frac (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a6ae2fdf2bc92d0b
  have hBridge7 : q11EdgeS001G011082P01AtanP6 = N3.frac (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fff3dd1f921a9237
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24502385769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24502385769 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24502385769 : Int) * (970223340068672539213809622304898706860904968319724588112984713816170602661587046707045736880390215217166577159084493293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (23772786560450289507553543337838815053975140558218615589778983215923876256731423976189455775370191664503949584685192337530979147317 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanH0) = N3.frac (23772786560450289507553543337838815053975140558218615589778983215923876256731423976189455775370191664503949584685192337530979147317) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24502385769 : Int) * (46827446688626578943881942689233196970272430979365941212702980031430333750290031495640628265697682362801236609957033139192161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) = N3.frac (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) / (13 : Rat)) = N3.frac (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23772786560450289507553543337838815053975140558218615589778983215923876256731423976189455775370191664503949584685192337530979147317 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanH0) - ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) / (13 : Rat))) = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23772786560450289507553543337838815053975140558218615589778983215923876256731423976189455775370191664503949584685192337530979147317 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1147384163342010062069727962164741074966777128881850770613424099946009782398026867341346715555650043182583314887413012491203401842756809 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (93403490300627024608164103549485814652808065750816923850708507165913528241165760834564003238911078649298415148187695033714300027843866126231643168065993289 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanH0) + ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) / (13 : Rat))) = N3.frac (93403490300627024608164103549485814652808065750816923850708507165913528241165760834564003238911078649298415148187695033714300027843866126231643168065993289) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49004771539 : Int) * 549755813888 - (24502385769 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G011082P01AtanUp - q11EdgeS001G011082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((93403490300627024608164103549485814652808065750816923850708507165913528241165760834564003238911078649298415148187695033714300027843866126231643168065993289 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanH0) + ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P01AtanUp - q11EdgeS001G011082P01AtanDown)) = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P01AtanSeries.lo = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfdd73404f1d3a5b
  have hBridge52 : q11EdgeS001G011082P01AtanSeries.hi = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30f53c9099f842f2
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanH0) - ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) / (13 : Rat))) = q11EdgeS001G011082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanH0) + ((q11EdgeS001G011082P01AtanDown * q11EdgeS001G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P01AtanUp - q11EdgeS001G011082P01AtanDown)) = q11EdgeS001G011082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2108a5081db63666 : q11EdgeS001G011082P01AtanShifted.lo = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f591c1e1374bd60 : q11EdgeS001G011082P01AtanShifted.hi = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanShifted_exact : atanS q11EdgeS001G011082P01AtanReduced = q11EdgeS001G011082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P01AtanReduced q11EdgeS001G011082P01AtanRatio q11EdgeS001G011082P01AtanIndex q11EdgeS001G011082P01AtanSeries q11EdgeS001G011082P01AtanShifted
    q11EdgeS001G011082P01AtanIndex_exact q11EdgeS001G011082P01AtanRatio_exact q11EdgeS001G011082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01AtanSeries.lo = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfdd73404f1d3a5b
  have hBridge5 : q11EdgeS001G011082P01AtanSeries.hi = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30f53c9099f842f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P01AtanSeries.lo) = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P01AtanSeries.hi) = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P01AtanShifted.lo = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2108a5081db63666
  have hBridge17 : q11EdgeS001G011082P01AtanShifted.hi = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f591c1e1374bd60
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P01AtanSeries.lo) = q11EdgeS001G011082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P01AtanSeries.hi) = q11EdgeS001G011082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd4a42bede087bd4 : q11EdgeS001G011082P01AtanPositive.lo = N3.frac (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c99ceebd0b5cdaf9 : q11EdgeS001G011082P01AtanPositive.hi = N3.frac (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P01AtanPositive_exact : atanP q11EdgeS001G011082P01AtanMagnitude = q11EdgeS001G011082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P01AtanMagnitude q11EdgeS001G011082P01AtanReduced q11EdgeS001G011082P01AtanShifted q11EdgeS001G011082P01AtanPositive
    q11EdgeS001G011082P01AtanReduced_exact q11EdgeS001G011082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01AtanMagnitude = N3.frac (5076449258464076051327) (226255211725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt7 : (1 : Int) * 226255211725000000000 < (5076449258464076051327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4850194046739076051326 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P01AtanShifted.lo = N3.frac (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2108a5081db63666
  have hBridge24 : q11EdgeS001G011082P01AtanShifted.hi = N3.frac (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f591c1e1374bd60
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (93403490302534294077686996752374595675160946287959469468877230384913782218573595985051421076887413127549486597852603943658469967735433157271052087494457929 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P01AtanShifted.hi) = N3.frac (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (93403490300627023724678297776138066859117534883966296126290117926888434868829203876136470792430390796461444170337161783125147564535846508005023749143250359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P01AtanShifted.lo) = N3.frac (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P01AtanPositive.lo = N3.frac (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd4a42bede087bd4
  have hBridge46 : q11EdgeS001G011082P01AtanPositive.hi = N3.frac (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c99ceebd0b5cdaf9
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P01AtanShifted.hi) = q11EdgeS001G011082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P01AtanShifted.lo) = q11EdgeS001G011082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P01AtanValue_exact : atanI q11EdgeS001G011082P01AtanArgument = q11EdgeS001G011082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P01AtanArgument q11EdgeS001G011082P01AtanMagnitude q11EdgeS001G011082P01AtanPositive q11EdgeS001G011082P01AtanValue
    q11EdgeS001G011082P01AtanMagnitude_exact q11EdgeS001G011082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01AtanArgument = N3.frac (5076449258464076051327) (226255211725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt7 : (0 : Int) * 226255211725000000000 ≤ (5076449258464076051327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076449258464076051327 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P01AtanPositive.lo = N3.frac (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd4a42bede087bd4
  have hBridge10 : q11EdgeS001G011082P01AtanPositive.hi = N3.frac (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c99ceebd0b5cdaf9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1678136464488 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16698024308414103979472442647734520486233219133177428613301617695623704212373570060210038393221109254576627369363163404790049643764076039754174693750451749133473697234944 rfl
  have hInt13 : (61047715080487203436250086620958834041581101916082659337523706869923752503690201974388870288772305577076807992504074362335559349227138484754887388748967927599293808952219 : Int) * 1099511627776 < ((1678136464488 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23300315517074641282773686338159360756062419149160313748426588596664258802776322877267419644110800673500003133709195373044746179019508902218260073302348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P01AtanPositive.lo) = N3.frac (1678136464488) 1099511627776 := root129_rdn_cert (1678136464488 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1678136464490 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16698043056347548120653892848371608767183683003946718441491502729170708721807054562822431974338533265656354749791341518595364072441081235687780039708423023354471207927807 rfl
  have hInt17 : (61047715080523581731452227882468718884531344161582677246515853557620409541108896871453088544027060136885350877087619634337189038058410363354488238940446421500134986693733 : Int) * 1099511627776 ≤ (1678136464490 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23300296769141197141592236137522272475111955278391023920236703563117254293342838374655026062993376662420275753281017259239431750342503706284654727344376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G011082P01AtanPositive.hi) = N3.frac (1678136464490) 1099511627776 := root129_rup_cert (1678136464490 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P01AtanValue.lo = N3.frac (209767058061) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G011082P01AtanValue.hi = N3.frac (839068232245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678136464488 : Int) * 137438953472 = (209767058061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P01AtanPositive.lo) = q11EdgeS001G011082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678136464490 : Int) * 549755813888 = (839068232245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P01AtanPositive.hi) = q11EdgeS001G011082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P01 : EV := ⟨⟨((-124957198225 : Rat) / 274877906944), ((-499828792897 : Rat) / 1099511627776)⟩, ⟨((1556365092261 : Rat) / 2199023255552), ((1556365092263 : Rat) / 2199023255552)⟩, ⟨((209767058061 : Rat) / 137438953472), ((839068232245 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G011082P01AtU_exact : edge q11EdgeS001G011082P01U q11EdgeS001G011082Y = q11EdgeS001G011082P01 := by
  refine q11Edge082_exact q11EdgeS001G011082P01U q11EdgeS001G011082Y q11EdgeS001G011082P01LogArgument q11EdgeS001G011082P01AtanArgument q11EdgeS001G011082P01LogValue q11EdgeS001G011082P01AtanValue q11EdgeS001G011082P01
    q11EdgeS001G011082P01LogArgument_exact q11EdgeS001G011082P01AtanArgument_exact q11EdgeS001G011082P01LogValue_exact q11EdgeS001G011082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P01U = N3.frac (5076449258464076051327) (2503904686854386802500) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (2503904686854386802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503904686854386802499 rfl
  have hInt18 : (0 : Int) * 2503904686854386802500 ≤ (5076449258464076051327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076449258464076051327 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P01LogValue.lo = N3.frac (1556365092261) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082P01LogValue.hi = N3.frac (1556365092263) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1556365092261 : Int) * (2199023255552 : Int) = (1556365092261 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) = N3.frac (1556365092261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1556365092263 : Int) * (2199023255552 : Int) = (1556365092263 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) = N3.frac (1556365092263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P01AtanValue.lo = N3.frac (209767058061) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G011082P01AtanValue.hi = N3.frac (839068232245) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1556365092261 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642658163291 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) - (1 : Rat)) = N3.frac (-642658163291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076449258464076051327 : Int) * (-642658163291 : Int) * (5506144636078444764606213652480000 : Int) = (-3262421556484482050851149663237157 : Int) * 2503904686854386802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3262421556484482050851149663237157) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075418874234071243087151104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (209767058061 : Int) * (1075418874234071243087151104 : Int) = (148315281670381009266328125 : Int) * 1001561874741754721 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.lo) = N3.frac (148315281670381009266328125) (1075418874234071243087151104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075418874234071243087151104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3262421556484482050851149663237157 : Int) * 1075418874234071243087151104 + (148315281670381009266328125 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (-2503047314332131283407549663237157 : Int) * 5506144636078444764606213652480000 * 1075418874234071243087151104 := rfl
  have hBridge57 : ((q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.lo)) = N3.frac (-2503047314332131283407549663237157) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1556365092263 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-642658163289 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) - (1 : Rat)) = N3.frac (-642658163289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076449258464076051327 : Int) * (-642658163289 : Int) * (5506144636078444764606213652480000 : Int) = (-3262421556474329152334221511134503 : Int) * 2503904686854386802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3262421556474329152334221511134503) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (839068232245 : Int) * (4301675496936284972348604416 : Int) = (593261126682231084601953125 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.hi) = N3.frac (593261126682231084601953125) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3262421556474329152334221511134503 : Int) * 4301675496936284972348604416 + (593261126682231084601953125 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (-2503047314321073364043721511134503 : Int) * 5506144636078444764606213652480000 * 4301675496936284972348604416 := rfl
  have hBridge77 : ((q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.hi)) = N3.frac (-2503047314321073364043721511134503) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-499828792900 : Int) * 5506144636078444764606213652480000 ≤ (-2503047314332131283407549663237157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2232034683681503525131372795527168 rfl
  have hInt80 : (-2503047314332131283407549663237157 : Int) * 1099511627776 < ((-499828792900 : Int)+1) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3274109952396941239474840856952831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.lo))) = N3.frac (-499828792900) 1099511627776 := root129_rdn_cert (-499828792900 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-499828792897 : Int)-1) * 5506144636078444764606213652480000 < (-2503047314321073364043721511134503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3378056331063055889042162080284671 rfl
  have hInt84 : (-2503047314321073364043721511134503 : Int) * 1099511627776 ≤ (-499828792897 : Int) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2128088305015388875564051572195328 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.hi))) = N3.frac (-499828792897) 1099511627776 := root129_rup_cert (-499828792897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P01.g.lo = N3.frac (-124957198225) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-499828792900 : Int) * 274877906944 = (-124957198225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.lo))) = q11EdgeS001G011082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P01.g.hi = N3.frac (-499828792897) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-499828792897 : Int) * 1099511627776 = (-499828792897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P01AtanValue.hi))) = q11EdgeS001G011082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P01.l.lo = N3.frac (1556365092261) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1556365092261 : Int) * 2199023255552 = (1556365092261 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.lo) = q11EdgeS001G011082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P01.l.hi = N3.frac (1556365092263) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1556365092263 : Int) * 2199023255552 = (1556365092263 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P01LogValue.hi) = q11EdgeS001G011082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P01.a.lo = N3.frac (209767058061) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209767058061 : Int) * 137438953472 = (209767058061 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G011082P01AtanValue.lo = q11EdgeS001G011082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P01.a.hi = N3.frac (839068232245) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839068232245 : Int) * 549755813888 = (839068232245 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G011082P01AtanValue.hi = q11EdgeS001G011082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P01_exact : edge (q11EdgeS001G011082X - pinnedEdge 1) q11EdgeS001G011082Y = q11EdgeS001G011082P01 := by
  rw [q11EdgeS001G011082P01U_exact]
  exact q11EdgeS001G011082P01AtU_exact

end Li2Lean.P0.Q11Data
end
