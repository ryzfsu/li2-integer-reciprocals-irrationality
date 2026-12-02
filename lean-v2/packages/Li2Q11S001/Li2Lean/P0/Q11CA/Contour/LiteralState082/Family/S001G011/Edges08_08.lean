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
def q11EdgeS001G011082P08U : Rat := ((5771065314932975198279 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082P08LogArgument : Rat := ((33509960552553338517993361509815739364561841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082P08AtanArgument : Rat := ((5771065314932975198279 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082P08U_exact : q11EdgeS001G011082X - pinnedEdge 8 = q11EdgeS001G011082P08U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (40 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (5771065314932975198279 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 8) = N3.frac (5771065314932975198279) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P08U = N3.frac (5771065314932975198279) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5771065314932975198279 : Int) * 5007809373708773605000 = (5771065314932975198279 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 8) = q11EdgeS001G011082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P08LogArgument_exact : q11EdgeS001G011082P08U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P08LogArgument := by
  have hBridge1 : q11EdgeS001G011082P08U = N3.frac (5771065314932975198279) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5771065314932975198279 : Int) * (5771065314932975198279 : Int) * (25078154723405459334410359353144696025000000 : Int) = (33305194869222440208090861509815739364561841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082P08U * q11EdgeS001G011082P08U) = N3.frac (33305194869222440208090861509815739364561841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08U ^ 2) = (q11EdgeS001G011082P08U * q11EdgeS001G011082P08U) := pow_two q11EdgeS001G011082P08U
  have hBridge8 : (q11EdgeS001G011082P08U ^ 2) = N3.frac (33305194869222440208090861509815739364561841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33305194869222440208090861509815739364561841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (33509960552553338517993361509815739364561841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P08U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P08LogArgument = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33509960552553338517993361509815739364561841 : Int) * 25078154723405459334410359353144696025000000 = (33509960552553338517993361509815739364561841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P08U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P08AtanArgument_exact : q11EdgeS001G011082P08U / q11EdgeS001G011082Y = q11EdgeS001G011082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P08U = N3.frac (5771065314932975198279) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5771065314932975198279 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (5771065314932975198279 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P08U / q11EdgeS001G011082Y) = N3.frac (5771065314932975198279) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P08AtanArgument = N3.frac (5771065314932975198279) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5771065314932975198279 : Int) * 452510423450000000000 = (5771065314932975198279 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P08U / q11EdgeS001G011082Y) = q11EdgeS001G011082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P08LogK : Int := 1
def q11EdgeS001G011082P08LogDown : Rat := ((734595341647 : Rat) / 1099511627776)
def q11EdgeS001G011082P08LogUp : Rat := ((45912208853 : Rat) / 68719476736)
def q11EdgeS001G011082P08LogY : Rat := ((-364916286129 : Rat) / 1834106969423)
theorem q11EdgeS001G011082P08LogK_exact : logRed q11EdgeS001G011082P08LogArgument = q11EdgeS001G011082P08LogK := by
  have hBridge1 : q11EdgeS001G011082P08LogArgument = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8889938574041938091392458486866936011920239 : Int) * 33509960552553338517993361509815739364561841 + (11878923876832770009829877453734060932064211 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P08LogArgument.num = (33509960552553338517993361509815739364561841 : Int) ∧ q11EdgeS001G011082P08LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (-8889938574041938091392458486866936011920239) (11878923876832770009829877453734060932064211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33509960552553338517993361509815739364561841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33509960552553338517993361509815739364561841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33509960552553338517993361509815739364561841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33509960552553338517993361509815739364561841 : Int) * 1 * (25078154723405459334410359353144696025000000 : Int) = (33509960552553338517993361509815739364561841 : Int) * 25078154723405459334410359353144696025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P08LogArgument / pow2z (0 : Int)) = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt41 : (4 : Int) * 25078154723405459334410359353144696025000000 < (33509960552553338517993361509815739364561841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217262764038178216338647116868433993685522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33509960552553338517993361509815739364561841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G011082P08LogDown_exact : rdn (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK) = q11EdgeS001G011082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogArgument = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50156309446810918668820718706289392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33509960552553338517993361509815739364561841 : Int) * 1 * (50156309446810918668820718706289392050000000 : Int) = (33509960552553338517993361509815739364561841 : Int) * 25078154723405459334410359353144696025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK) = N3.frac (33509960552553338517993361509815739364561841) (50156309446810918668820718706289392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50156309446810918668820718706289392050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734595341647 : Int) * 50156309446810918668820718706289392050000000 ≤ (33509960552553338517993361509815739364561841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14749252849754074180788789932673980575295616 rfl
  have hInt18 : (33509960552553338517993361509815739364561841 : Int) * 1099511627776 < ((734595341647 : Int)+1) * 50156309446810918668820718706289392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35407056597056844488031928773615411474704383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK)) = N3.frac (734595341647) 1099511627776 := root129_rdn_cert (734595341647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P08LogDown = N3.frac (734595341647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734595341647 : Int) * 1099511627776 = (734595341647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK)) = q11EdgeS001G011082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P08LogUp_exact : rup (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK) = q11EdgeS001G011082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogArgument = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50156309446810918668820718706289392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33509960552553338517993361509815739364561841 : Int) * 1 * (50156309446810918668820718706289392050000000 : Int) = (33509960552553338517993361509815739364561841 : Int) * 25078154723405459334410359353144696025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK) = N3.frac (33509960552553338517993361509815739364561841) (50156309446810918668820718706289392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50156309446810918668820718706289392050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734595341648 : Int)-1) * 50156309446810918668820718706289392050000000 < (33509960552553338517993361509815739364561841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14749252849754074180788789932673980575295615 rfl
  have hInt18 : (33509960552553338517993361509815739364561841 : Int) * 1099511627776 ≤ (734595341648 : Int) * 50156309446810918668820718706289392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35407056597056844488031928773615411474704384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK)) = N3.frac (734595341648) 1099511627776 := root129_rup_cert (734595341648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P08LogUp = N3.frac (45912208853) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734595341648 : Int) * 68719476736 = (45912208853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P08LogArgument / pow2z q11EdgeS001G011082P08LogK)) = q11EdgeS001G011082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P08LogY_exact : logCoordinate q11EdgeS001G011082P08LogDown = q11EdgeS001G011082P08LogY := by
  have hBridge1 : q11EdgeS001G011082P08LogDown = N3.frac (734595341647) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734595341647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364916286129 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P08LogDown - (1 : Rat)) = N3.frac (-364916286129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734595341647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834106969423 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P08LogDown + (1 : Rat)) = N3.frac (1834106969423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364916286129 : Int) * 1099511627776 * (1834106969423 : Int) = (-364916286129 : Int) * 1099511627776 * (1834106969423 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P08LogDown - (1 : Rat)) / (q11EdgeS001G011082P08LogDown + (1 : Rat))) = N3.frac (-364916286129) (1834106969423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P08LogDown = ((q11EdgeS001G011082P08LogDown - (1 : Rat)) / (q11EdgeS001G011082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P08LogDown = N3.frac (-364916286129) (1834106969423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt23 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364916286129 : Int) * 1834106969423 = (-364916286129 : Int) * 1834106969423 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P08LogDown = q11EdgeS001G011082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P08LogH0 : Rat := ((168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228 : Rat) / 165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865)
def q11EdgeS001G011082P08LogH1 : Rat := ((50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529 : Rat) / 147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555)
def q11EdgeS001G011082P08LogH2 : Rat := ((3016668420846446970234452024910448126745642279545995493107101325189655826528 : Rat) / 14655771876241051551850296431783080478115361766643679285632909217783401519265)
def q11EdgeS001G011082P08LogH3 : Rat := ((128434280225468745639479730243656592510312630358135 : Rat) / 871343447712388686092417683085703418708793769286157)
def q11EdgeS001G011082P08LogH4 : Rat := ((38201907191085875806723988 : Rat) / 333030889153316124238339971)
def q11EdgeS001G011082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P08LogP1 : Rat := ((133163895882182197804641 : Rat) / 3363948375286021456952929)
def q11EdgeS001G011082P08LogP2 : Rat := ((17732623166520660896898319396816740000001138881 : Rat) / 11316148671589463455745684195918226216997321679041)
def q11EdgeS001G011082P08LogP3 : Rat := ((2361345185064529280887862743084268695435118775182704685883617947346721 : Rat) / 38066939938288445589221549173462546696403537056217348793851712253982861089)
def q11EdgeS001G011082P08LogP4 : Rat := ((314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161 : Rat) / 128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681)
def q11EdgeS001G011082P08LogP5 : Rat := ((41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201 : Rat) / 430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649)
def q11EdgeS001G011082P08LogP6 : Rat := ((5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841 : Rat) / 1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921)
theorem q11EdgeS001G011082P08LogH6_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 6 0 = q11EdgeS001G011082P08LogH6 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P08LogH5_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 5 1 = q11EdgeS001G011082P08LogH5 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133163895882182197804641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3363948375286021456952929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH6)) = q11EdgeS001G011082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 5 0 q11EdgeS001G011082P08LogH6 q11EdgeS001G011082P08LogH5 q11EdgeS001G011082P08LogH6_exact hBridge32
theorem q11EdgeS001G011082P08LogH4_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 4 2 = q11EdgeS001G011082P08LogH4 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH4 = N3.frac (38201907191085875806723988) (333030889153316124238339971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37003432128146236026482219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133163895882182197804641 : Int) * (1 : Int) * (37003432128146236026482219 : Int) = (133163895882182197804641 : Int) * 3363948375286021456952929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH5) = N3.frac (133163895882182197804641) (37003432128146236026482219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37003432128146236026482219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333030889153316124238339971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37003432128146236026482219 + (133163895882182197804641 : Int) * 9) * (333030889153316124238339971 : Int) = (38201907191085875806723988 : Int) * 9 * 37003432128146236026482219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH5)) = N3.frac (38201907191085875806723988) (333030889153316124238339971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333030889153316124238339971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333030889153316124238339971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38201907191085875806723988 : Int) * 333030889153316124238339971 = (38201907191085875806723988 : Int) * 333030889153316124238339971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH5)) = q11EdgeS001G011082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 4 1 q11EdgeS001G011082P08LogH5 q11EdgeS001G011082P08LogH4 q11EdgeS001G011082P08LogH5_exact hBridge32
theorem q11EdgeS001G011082P08LogH3_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 3 3 = q11EdgeS001G011082P08LogH3 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH3 = N3.frac (128434280225468745639479730243656592510312630358135) (871343447712388686092417683085703418708793769286157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P08LogH4 = N3.frac (38201907191085875806723988) (333030889153316124238339971) := rfl
  have hInt19 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333030889153316124238339971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124477635387484098013202526155100488386970538469451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133163895882182197804641 : Int) * (38201907191085875806723988 : Int) * (124477635387484098013202526155100488386970538469451 : Int) = (565234976854949660896743441222300589048870269812 : Int) * 3363948375286021456952929 * 333030889153316124238339971 := rfl
  have hBridge23 : ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH4) = N3.frac (565234976854949660896743441222300589048870269812) (124477635387484098013202526155100488386970538469451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124477635387484098013202526155100488386970538469451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (871343447712388686092417683085703418708793769286157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124477635387484098013202526155100488386970538469451 + (565234976854949660896743441222300589048870269812 : Int) * 7) * (871343447712388686092417683085703418708793769286157 : Int) = (128434280225468745639479730243656592510312630358135 : Int) * 7 * 124477635387484098013202526155100488386970538469451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH4)) = N3.frac (128434280225468745639479730243656592510312630358135) (871343447712388686092417683085703418708793769286157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871343447712388686092417683085703418708793769286157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (871343447712388686092417683085703418708793769286157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128434280225468745639479730243656592510312630358135 : Int) * 871343447712388686092417683085703418708793769286157 = (128434280225468745639479730243656592510312630358135 : Int) * 871343447712388686092417683085703418708793769286157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH4)) = q11EdgeS001G011082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 3 2 q11EdgeS001G011082P08LogH4 q11EdgeS001G011082P08LogH3 q11EdgeS001G011082P08LogH4_exact hBridge32
theorem q11EdgeS001G011082P08LogH2_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 2 4 = q11EdgeS001G011082P08LogH2 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH2 = N3.frac (3016668420846446970234452024910448126745642279545995493107101325189655826528) (14655771876241051551850296431783080478115361766643679285632909217783401519265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P08LogH3 = N3.frac (128434280225468745639479730243656592510312630358135) (871343447712388686092417683085703418708793769286157) := rfl
  have hInt19 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (871343447712388686092417683085703418708793769286157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2931154375248210310370059286356616095623072353328735857126581843556680303853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133163895882182197804641 : Int) * (128434280225468745639479730243656592510312630358135 : Int) * (2931154375248210310370059286356616095623072353328735857126581843556680303853 : Int) = (17102809119647331972878547710766406224513985243451927196103896326595104535 : Int) * 3363948375286021456952929 * 871343447712388686092417683085703418708793769286157 := rfl
  have hBridge23 : ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH3) = N3.frac (17102809119647331972878547710766406224513985243451927196103896326595104535) (2931154375248210310370059286356616095623072353328735857126581843556680303853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2931154375248210310370059286356616095623072353328735857126581843556680303853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14655771876241051551850296431783080478115361766643679285632909217783401519265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2931154375248210310370059286356616095623072353328735857126581843556680303853 + (17102809119647331972878547710766406224513985243451927196103896326595104535 : Int) * 5) * (14655771876241051551850296431783080478115361766643679285632909217783401519265 : Int) = (3016668420846446970234452024910448126745642279545995493107101325189655826528 : Int) * 5 * 2931154375248210310370059286356616095623072353328735857126581843556680303853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH3)) = N3.frac (3016668420846446970234452024910448126745642279545995493107101325189655826528) (14655771876241051551850296431783080478115361766643679285632909217783401519265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14655771876241051551850296431783080478115361766643679285632909217783401519265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14655771876241051551850296431783080478115361766643679285632909217783401519265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3016668420846446970234452024910448126745642279545995493107101325189655826528 : Int) * 14655771876241051551850296431783080478115361766643679285632909217783401519265 = (3016668420846446970234452024910448126745642279545995493107101325189655826528 : Int) * 14655771876241051551850296431783080478115361766643679285632909217783401519265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH3)) = q11EdgeS001G011082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 2 3 q11EdgeS001G011082P08LogH3 q11EdgeS001G011082P08LogH2 q11EdgeS001G011082P08LogH3_exact hBridge32
theorem q11EdgeS001G011082P08LogH1_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 1 5 = q11EdgeS001G011082P08LogH1 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH1 = N3.frac (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529) (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P08LogH2 = N3.frac (3016668420846446970234452024910448126745642279545995493107101325189655826528) (14655771876241051551850296431783080478115361766643679285632909217783401519265) := rfl
  have hInt19 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14655771876241051551850296431783080478115361766643679285632909217783401519265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49301259991643651700950260335050782220553746760396485142318136765084753876669140087540906376191677185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133163895882182197804641 : Int) * (3016668420846446970234452024910448126745642279545995493107101325189655826528 : Int) * (49301259991643651700950260335050782220553746760396485142318136765084753876669140087540906376191677185 : Int) = (401711319504663253017542977491440727755920968703996649013302080739406546496525942682251775929316448 : Int) * 3363948375286021456952929 * 14655771876241051551850296431783080478115361766643679285632909217783401519265 := rfl
  have hBridge23 : ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH2) = N3.frac (401711319504663253017542977491440727755920968703996649013302080739406546496525942682251775929316448) (49301259991643651700950260335050782220553746760396485142318136765084753876669140087540906376191677185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49301259991643651700950260335050782220553746760396485142318136765084753876669140087540906376191677185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49301259991643651700950260335050782220553746760396485142318136765084753876669140087540906376191677185 + (401711319504663253017542977491440727755920968703996649013302080739406546496525942682251775929316448 : Int) * 3) * (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 : Int) = (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529 : Int) * 3 * 49301259991643651700950260335050782220553746760396485142318136765084753876669140087540906376191677185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH2)) = N3.frac (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529) (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529 : Int) * 147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 = (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529 : Int) * 147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH2)) = q11EdgeS001G011082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 1 4 q11EdgeS001G011082P08LogH2 q11EdgeS001G011082P08LogH1 q11EdgeS001G011082P08LogH2_exact hBridge32
theorem q11EdgeS001G011082P08LogH0_exact : hsum (q11EdgeS001G011082P08LogY ^ 2) 0 6 = q11EdgeS001G011082P08LogH0 := by
  have hBridge1 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt2 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge6 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge8 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P08LogH0 = N3.frac (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228) (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P08LogH1 = N3.frac (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529) (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555) := rfl
  have hInt19 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133163895882182197804641 : Int) * (50506393950157641460002889267525104403821509666508475089358043007302973516158717915587661703979626529 : Int) * (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) = (2241876061787756339654854473363257058361909096900240573153972429816224334224236540134306310312038319890950910248191627640363 : Int) * 3363948375286021456952929 * 147903779974930955102850781005152346661661240281189455426954410295254261630007420262622719128575031555 := rfl
  have hBridge23 : ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH1) = N3.frac (2241876061787756339654854473363257058361909096900240573153972429816224334224236540134306310312038319890950910248191627640363) (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 + (2241876061787756339654854473363257058361909096900240573153972429816224334224236540134306310312038319890950910248191627640363 : Int) * 1) * (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) = (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228 : Int) * 1 * 165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH1)) = N3.frac (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228) (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228 : Int) * 165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 = (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228 : Int) * 165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P08LogY ^ 2) * q11EdgeS001G011082P08LogH1)) = q11EdgeS001G011082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 0 5 q11EdgeS001G011082P08LogH1 q11EdgeS001G011082P08LogH0 q11EdgeS001G011082P08LogH1_exact hBridge32
theorem q11EdgeS001G011082P08LogP0_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P08LogP0 := by
  have hBridge1 : q11EdgeS001G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P08LogP1_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P08LogP1 := by
  have hBridge1 : q11EdgeS001G011082P08LogP1 = N3.frac (133163895882182197804641) (3363948375286021456952929) := rfl
  have hBridge2 : q11EdgeS001G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt4 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge8 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge10 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133163895882182197804641 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1 * 3363948375286021456952929 := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogP0 * (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133163895882182197804641 : Int) * 3363948375286021456952929 = (133163895882182197804641 : Int) * 3363948375286021456952929 := rfl
  have hBridge19 : (q11EdgeS001G011082P08LogP0 * (q11EdgeS001G011082P08LogY ^ 2)) = q11EdgeS001G011082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 0 q11EdgeS001G011082P08LogP0 q11EdgeS001G011082P08LogP1 q11EdgeS001G011082P08LogP0_exact hBridge19
theorem q11EdgeS001G011082P08LogP2_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P08LogP2 := by
  have hBridge1 : q11EdgeS001G011082P08LogP2 = N3.frac (17732623166520660896898319396816740000001138881) (11316148671589463455745684195918226216997321679041) := rfl
  have hBridge2 : q11EdgeS001G011082P08LogP1 = N3.frac (133163895882182197804641) (3363948375286021456952929) := rfl
  have hBridge3 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt4 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge8 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge10 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge9.trans hBridge8
  have hInt11 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11316148671589463455745684195918226216997321679041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133163895882182197804641 : Int) * (133163895882182197804641 : Int) * (11316148671589463455745684195918226216997321679041 : Int) = (17732623166520660896898319396816740000001138881 : Int) * 3363948375286021456952929 * 3363948375286021456952929 := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogP1 * (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (17732623166520660896898319396816740000001138881) (11316148671589463455745684195918226216997321679041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11316148671589463455745684195918226216997321679041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11316148671589463455745684195918226216997321679041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17732623166520660896898319396816740000001138881 : Int) * 11316148671589463455745684195918226216997321679041 = (17732623166520660896898319396816740000001138881 : Int) * 11316148671589463455745684195918226216997321679041 := rfl
  have hBridge19 : (q11EdgeS001G011082P08LogP1 * (q11EdgeS001G011082P08LogY ^ 2)) = q11EdgeS001G011082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 1 q11EdgeS001G011082P08LogP1 q11EdgeS001G011082P08LogP2 q11EdgeS001G011082P08LogP1_exact hBridge19
theorem q11EdgeS001G011082P08LogP3_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P08LogP3 := by
  have hBridge1 : q11EdgeS001G011082P08LogP3 = N3.frac (2361345185064529280887862743084268695435118775182704685883617947346721) (38066939938288445589221549173462546696403537056217348793851712253982861089) := rfl
  have hBridge2 : q11EdgeS001G011082P08LogP2 = N3.frac (17732623166520660896898319396816740000001138881) (11316148671589463455745684195918226216997321679041) := rfl
  have hBridge3 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt4 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge8 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge10 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge9.trans hBridge8
  have hInt11 : (11316148671589463455745684195918226216997321679041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38066939938288445589221549173462546696403537056217348793851712253982861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17732623166520660896898319396816740000001138881 : Int) * (133163895882182197804641 : Int) * (38066939938288445589221549173462546696403537056217348793851712253982861089 : Int) = (2361345185064529280887862743084268695435118775182704685883617947346721 : Int) * 11316148671589463455745684195918226216997321679041 * 3363948375286021456952929 := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogP2 * (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (2361345185064529280887862743084268695435118775182704685883617947346721) (38066939938288445589221549173462546696403537056217348793851712253982861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38066939938288445589221549173462546696403537056217348793851712253982861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38066939938288445589221549173462546696403537056217348793851712253982861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2361345185064529280887862743084268695435118775182704685883617947346721 : Int) * 38066939938288445589221549173462546696403537056217348793851712253982861089 = (2361345185064529280887862743084268695435118775182704685883617947346721 : Int) * 38066939938288445589221549173462546696403537056217348793851712253982861089 := rfl
  have hBridge19 : (q11EdgeS001G011082P08LogP2 * (q11EdgeS001G011082P08LogY ^ 2)) = q11EdgeS001G011082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 2 q11EdgeS001G011082P08LogP2 q11EdgeS001G011082P08LogP3 q11EdgeS001G011082P08LogP2_exact hBridge19
theorem q11EdgeS001G011082P08LogP4_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P08LogP4 := by
  have hBridge1 : q11EdgeS001G011082P08LogP4 = N3.frac (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161) (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681) := rfl
  have hBridge2 : q11EdgeS001G011082P08LogP3 = N3.frac (2361345185064529280887862743084268695435118775182704685883617947346721) (38066939938288445589221549173462546696403537056217348793851712253982861089) := rfl
  have hBridge3 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt4 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge8 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge10 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge9.trans hBridge8
  have hInt11 : (38066939938288445589221549173462546696403537056217348793851712253982861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2361345185064529280887862743084268695435118775182704685883617947346721 : Int) * (133163895882182197804641 : Int) * (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 : Int) = (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161 : Int) * 38066939938288445589221549173462546696403537056217348793851712253982861089 * 3363948375286021456952929 := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogP3 * (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161) (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161 : Int) * 128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 = (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161 : Int) * 128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 := rfl
  have hBridge19 : (q11EdgeS001G011082P08LogP3 * (q11EdgeS001G011082P08LogY ^ 2)) = q11EdgeS001G011082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 3 q11EdgeS001G011082P08LogP3 q11EdgeS001G011082P08LogP4 q11EdgeS001G011082P08LogP3_exact hBridge19
theorem q11EdgeS001G011082P08LogP5_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P08LogP5 := by
  have hBridge1 : q11EdgeS001G011082P08LogP5 = N3.frac (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201) (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649) := rfl
  have hBridge2 : q11EdgeS001G011082P08LogP4 = N3.frac (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161) (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681) := rfl
  have hBridge3 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt4 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge8 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge10 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge9.trans hBridge8
  have hInt11 : (128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314445924365825230520210039934478303142126615226304292017250985137385932091335881297049932161 : Int) * (133163895882182197804641 : Int) * (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 : Int) = (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201 : Int) * 128055220757515978444026650220911122650788952624406454915112043545674685393945818409197159418679681 * 3363948375286021456952929 := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogP4 * (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201) (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201 : Int) * 430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 = (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201 : Int) * 430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 := rfl
  have hBridge19 : (q11EdgeS001G011082P08LogP4 * (q11EdgeS001G011082P08LogY ^ 2)) = q11EdgeS001G011082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 4 q11EdgeS001G011082P08LogP4 q11EdgeS001G011082P08LogP5 q11EdgeS001G011082P08LogP4_exact hBridge19
theorem q11EdgeS001G011082P08LogP6_exact : (q11EdgeS001G011082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P08LogP6 := by
  have hBridge1 : q11EdgeS001G011082P08LogP6 = N3.frac (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841) (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921) := rfl
  have hBridge2 : q11EdgeS001G011082P08LogP5 = N3.frac (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201) (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649) := rfl
  have hBridge3 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hInt4 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge8 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge10 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge9.trans hBridge8
  have hInt11 : (430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41872844332827289233099661741773000881264450924372802971333222698098168637454100047931667187511840730231492180959201 : Int) * (133163895882182197804641 : Int) * (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 : Int) = (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841 : Int) * 430771151814138685534812155026391422882222782364359930326043343034443317983472351238318418325361027664321090884918545735649 * 3363948375286021456952929 := rfl
  have hBridge15 : (q11EdgeS001G011082P08LogP5 * (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841) (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841 : Int) * 1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 = (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841 : Int) * 1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 := rfl
  have hBridge19 : (q11EdgeS001G011082P08LogP5 * (q11EdgeS001G011082P08LogY ^ 2)) = q11EdgeS001G011082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08LogY ^ 2) 5 q11EdgeS001G011082P08LogP5 q11EdgeS001G011082P08LogP6 q11EdgeS001G011082P08LogP5_exact hBridge19
def q11EdgeS001G011082P08LogPositive : QI := ⟨((318688591687 : Rat) / 1099511627776), ((318688595195 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P08LogPositive_exact : logPos q11EdgeS001G011082P08LogArgument q11EdgeS001G011082P08LogK = q11EdgeS001G011082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P08LogArgument q11EdgeS001G011082P08LogK q11EdgeS001G011082P08LogDown q11EdgeS001G011082P08LogUp q11EdgeS001G011082P08LogY q11EdgeS001G011082P08LogH0 q11EdgeS001G011082P08LogP6 q11EdgeS001G011082P08LogPositive
    q11EdgeS001G011082P08LogDown_exact q11EdgeS001G011082P08LogUp_exact q11EdgeS001G011082P08LogY_exact q11EdgeS001G011082P08LogH0_exact q11EdgeS001G011082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08LogDown = N3.frac (734595341647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P08LogUp = N3.frac (45912208853) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G011082P08LogY = N3.frac (-364916286129) (1834106969423) := rfl
  have hBridge7 : q11EdgeS001G011082P08LogH0 = N3.frac (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228) (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865) := rfl
  have hBridge8 : q11EdgeS001G011082P08LogP6 = N3.frac (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841) (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734595341647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734595341646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834106969423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834106969422 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364916286129 : Int) * 1 < (0 : Int) * 1834106969423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364916286128 rfl
  have hBridge16 : q11EdgeS001G011082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082P08LogY) = N3.frac (364916286129) (1834106969423) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364916286129) (1834106969423))
  have hInt18 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364916286129 : Int) * (168088769510231150270557534158523954868017680307178813748680659498076901757861091766886897365576033970654570900941831735865228 : Int) * (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) = (-61338329509667041625059568899348618758918222258005312610680350637648652207117461238241625206637600327340407384309806785310368292229822412 : Int) * 1834106969423 * 165846893448443393930902679685160697809655771210278573175526687068260677423636855226752591055263995650763619990693640108224865 := rfl
  have hBridge22 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0) = N3.frac (-61338329509667041625059568899348618758918222258005312610680350637648652207117461238241625206637600327340407384309806785310368292229822412) (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61338329509667041625059568899348618758918222258005312610680350637648652207117461238241625206637600327340407384309806785310368292229822412 : Int) * (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) = (-122676659019334083250119137798697237517836444516010625221360701275297304414234922476483250413275200654680814768619613570620736584459644824 : Int) * 1 * 304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) = N3.frac (-122676659019334083250119137798697237517836444516010625221360701275297304414234922476483250413275200654680814768619613570620736584459644824) (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2657789582956643562874822822087155088048035264552333068486157072960230737565659154544965863445732947508942139434476909092410545295228195602482544864845625933583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364916286129 : Int) * (5575951083027436038436298454737764554312304326404611532293694505918288202685276621388430474084640052277060986814989169049002605523789451841 : Int) * (2657789582956643562874822822087155088048035264552333068486157072960230737565659154544965863445732947508942139434476909092410545295228195602482544864845625933583 : Int) = (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * 1834106969423 * 1449091916265259925684638665980965983853740350398396474479365747535883784299595185599143263457768011493939354075122410332346196828962462954270265921 := rfl
  have hBridge32 : ((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) = N3.frac (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489) (2657789582956643562874822822087155088048035264552333068486157072960230737565659154544965863445732947508942139434476909092410545295228195602482544864845625933583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834106969423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364916286129 : Int) * (-364916286129 : Int) * (3363948375286021456952929 : Int) = (133163895882182197804641 : Int) * 1834106969423 * 1834106969423 := rfl
  have hBridge37 : (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) = N3.frac (133163895882182197804641) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082P08LogY ^ 2) = (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogY) := pow_two q11EdgeS001G011082P08LogY
  have hBridge39 : (q11EdgeS001G011082P08LogY ^ 2) = N3.frac (133163895882182197804641) (3363948375286021456952929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3363948375286021456952929 - (133163895882182197804641 : Int) * 1) * (3363948375286021456952929 : Int) = (3230784479403839259148288 : Int) * 1 * 3363948375286021456952929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2)) = N3.frac (3230784479403839259148288) (3363948375286021456952929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2657789582956643562874822822087155088048035264552333068486157072960230737565659154544965863445732947508942139434476909092410545295228195602482544864845625933583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3363948375286021456952929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2552579402591882596684355802307139107816199894217617027264670240992932623552652824136523803277451617470356714690871144954263664604197791857870913289425860427776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3230784479403839259148288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * 3363948375286021456952929 * (2552579402591882596684355802307139107816199894217617027264670240992932623552652824136523803277451617470356714690871144954263664604197791857870913289425860427776 : Int) = (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * 2657789582956643562874822822087155088048035264552333068486157072960230737565659154544965863445732947508942139434476909092410545295228195602482544864845625933583 * (3230784479403839259148288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))) = N3.frac (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489) (2552579402591882596684355802307139107816199894217617027264670240992932623552652824136523803277451617470356714690871144954263664604197791857870913289425860427776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2552579402591882596684355802307139107816199894217617027264670240992932623552652824136523803277451617470356714690871144954263664604197791857870913289425860427776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * (1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 : Int) = (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * 1 * 2552579402591882596684355802307139107816199894217617027264670240992932623552652824136523803277451617470356714690871144954263664604197791857870913289425860427776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2)))) = N3.frac (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489) (1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G011082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G011082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G011082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((45912208853 : Int) * 1099511627776 - (734595341647 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082P08LogUp - q11EdgeS001G011082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734595341647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734595341647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734595341647 : Int) = (1 : Int) * 1099511627776 * (734595341647 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082P08LogUp - q11EdgeS001G011082P08LogDown) / q11EdgeS001G011082P08LogDown) = N3.frac (1) (734595341647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122676659019334083250119137798697237517836444516010625221360701275297304414234922476483250413275200654680814768619613570620736584459644824 : Int) * 1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 - (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * 304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895) * (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) = (-198170923755771598015975606992679962629830219055513797442763769296626513663719400684441274017088216404425379085211455369036326344635177857810716178761381012023921 : Int) * 304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 * 1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) = N3.frac (-198170923755771598015975606992679962629830219055513797442763769296626513663719400684441274017088216404425379085211455369036326344635177857810716178761381012023921) (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-198170923755771598015975606992679962629830219055513797442763769296626513663719400684441274017088216404425379085211455369036326344635177857810716178761381012023921 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880) * (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 : Int) = (13582407983413157453385073254359923487003854078585525988076745947002916616488097277373006581063147193892108450626484784743877308044403781518037716199876405487745689097838783071 : Int) * 491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogK : Rat) * L2.lo)) = N3.frac (13582407983413157453385073254359923487003854078585525988076745947002916616488097277373006581063147193892108450626484784743877308044403781518037716199876405487745689097838783071) (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122676659019334083250119137798697237517836444516010625221360701275297304414234922476483250413275200654680814768619613570620736584459644824 : Int) * 1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 + (2034755360855347284959266528648726645763263006399589831743578947984193341664985549706094896131293628680709505047761683998721785619385667524362421813489 : Int) * 304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895) * (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) = (-198170922189009970157358197574044735570310701817801282515079598854070723715890527602402400743395146383329285001065136482259829665619402930883752185002316215637391 : Int) * 304180943130943706939372464904099795244415660641325886714557793450626875801227588046829392254183104574227915756871931722536548881363302895 * 1276289701295941298342177901153569553908099947108808513632335120496466311776326412068261901638725808735178357345435572477131832302098895928935456644712930213888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) = N3.frac (-198170922189009970157358197574044735570310701817801282515079598854070723715890527602402400743395146383329285001065136482259829665619402930883752185002316215637391) (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734595341647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-198170922189009970157358197574044735570310701817801282515079598854070723715890527602402400743395146383329285001065136482259829665619402930883752185002316215637391 : Int) * 734595341647 + (1 : Int) * 491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880) * (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) = (-198170922188341069189517511971780869718649381422591010981468217570477903691584676506202758484290330892142969658554003348115313552206979545995349870850089849214351 : Int) * 491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 * 734595341647 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogUp - q11EdgeS001G011082P08LogDown) / q11EdgeS001G011082P08LogDown)) = N3.frac (-198170922188341069189517511971780869718649381422591010981468217570477903691584676506202758484290330892142969658554003348115313552206979545995349870850089849214351) (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-198170922188341069189517511971780869718649381422591010981468217570477903691584676506202758484290330892142969658554003348115313552206979545995349870850089849214351 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880) * (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 : Int) = (13582408132894981262717869976380838548100291163247668812206820467665748995818081293756144766834304571223717247584298186660768068466747131663288233410607839140834273121144149409 : Int) * 491371534998937399861738491944124278254618479636891277748449021391139530033885668646280832130909436363043667577992695403695755436308074932640150808214478132346880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogUp - q11EdgeS001G011082P08LogDown) / q11EdgeS001G011082P08LogDown)) + ((q11EdgeS001G011082P08LogK : Rat) * L2.hi)) = N3.frac (13582408132894981262717869976380838548100291163247668812206820467665748995818081293756144766834304571223717247584298186660768068466747131663288233410607839140834273121144149409) (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318688591687 : Int) * 46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 ≤ (13582407983413157453385073254359923487003854078585525988076745947002916616488097277373006581063147193892108450626484784743877308044403781518037716199876405487745689097838783071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30201583611448722315019720803487886297632330990508003533108531060808382127369379995980357927327786400147276429232649242590639856257105298000202994116118384691537298018162180096 rfl
  have hInt115 : (13582407983413157453385073254359923487003854078585525988076745947002916616488097277373006581063147193892108450626484784743877308044403781518037716199876405487745689097838783071 : Int) * 1099511627776 < ((318688591687 : Int)+1) * 46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16659257662711414848308306153463663065944413054453093969451991151328795343208400598490699214062960323318039158573355796976902738300473259266046739638466703308462701981837819903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogK : Rat) * L2.lo))) = N3.frac (318688591687) 1099511627776 := root129_rdn_cert (318688591687 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318688595195 : Int)-1) * 46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 < (13582408132894981262717869976380838548100291163247668812206820467665748995818081293756144766834304571223717247584298186660768068466747131663288233410607839140834273121144149409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46234654656584074855362485917582298504835544875394989423530908955476814908579353902371692851327258887212000336881654139963934901402627178939608548263789878078967760228538384383 rfl
  have hInt119 : (13582408132894981262717869976380838548100291163247668812206820467665748995818081293756144766834304571223717247584298186660768068466747131663288233410607839140834273121144149409 : Int) * 1099511627776 ≤ (318688595195 : Int) * 46860841274160137163328026956951549363576744044961097502560522212137177470577780594471057141390746723465315587806005039567542594557578557266249733754585088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626186617576062307965541039369250858741199169566108079029613256660362561998426692099364290063487836253315250924350899603607693154951378326641185490795209921032239771461615616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogUp - q11EdgeS001G011082P08LogDown) / q11EdgeS001G011082P08LogDown)) + ((q11EdgeS001G011082P08LogK : Rat) * L2.hi))) = N3.frac (318688595195) 1099511627776 := root129_rup_cert (318688595195 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082P08LogPositive.lo = N3.frac (318688591687) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G011082P08LogPositive.hi = N3.frac (318688595195) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318688591687 : Int) * 1099511627776 = (318688591687 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogK : Rat) * L2.lo))) = q11EdgeS001G011082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318688595195 : Int) * 1099511627776 = (318688595195 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082P08LogY * q11EdgeS001G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P08LogY) * q11EdgeS001G011082P08LogP6) / ((1 : Rat) - (q11EdgeS001G011082P08LogY ^ 2))))) + ((q11EdgeS001G011082P08LogUp - q11EdgeS001G011082P08LogDown) / q11EdgeS001G011082P08LogDown)) + ((q11EdgeS001G011082P08LogK : Rat) * L2.hi))) = q11EdgeS001G011082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082P08LogValue : QI := ⟨((318688591687 : Rat) / 1099511627776), ((318688595195 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P08LogValue_exact : logI q11EdgeS001G011082P08LogArgument = q11EdgeS001G011082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P08LogArgument q11EdgeS001G011082P08LogK q11EdgeS001G011082P08LogPositive q11EdgeS001G011082P08LogValue q11EdgeS001G011082P08LogK_exact q11EdgeS001G011082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08LogArgument = N3.frac (33509960552553338517993361509815739364561841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (33509960552553338517993361509815739364561841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33509960552553338517993361509815739364561840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P08LogPositive.lo = N3.frac (318688591687) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082P08LogPositive.hi = N3.frac (318688595195) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082P08LogValue.lo = N3.frac (318688591687) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082P08LogValue.hi = N3.frac (318688595195) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318688591687 : Int) * 1099511627776 = (318688591687 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082P08LogPositive.lo = q11EdgeS001G011082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318688595195 : Int) * 1099511627776 = (318688595195 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082P08LogPositive.hi = q11EdgeS001G011082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P08AtanMagnitude : Rat := ((5771065314932975198279 : Rat) / 452510423450000000000)
def q11EdgeS001G011082P08AtanReduced : Rat := ((452510423450000000000 : Rat) / 5771065314932975198279)
def q11EdgeS001G011082P08AtanRatio : Rat := ((452510423450000000000 : Rat) / 5771065314932975198279)
def q11EdgeS001G011082P08AtanDown : Rat := ((86212933855 : Rat) / 1099511627776)
def q11EdgeS001G011082P08AtanUp : Rat := ((2694154183 : Rat) / 34359738368)
def q11EdgeS001G011082P08AtanIndex : Nat := 0
theorem q11EdgeS001G011082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P08AtanArgument = q11EdgeS001G011082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P08AtanArgument = N3.frac (5771065314932975198279) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (5771065314932975198279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771065314932975198279 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P08AtanMagnitude = N3.frac (5771065314932975198279) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5771065314932975198279 : Int) * 452510423450000000000 = (5771065314932975198279 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P08AtanArgument = q11EdgeS001G011082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P08AtanMagnitude = q11EdgeS001G011082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P08AtanMagnitude = N3.frac (5771065314932975198279) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (5771065314932975198279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5318554891482975198278 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (5771065314932975198279 : Int) = (452510423450000000000 : Int) * 1 * (5771065314932975198279 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P08AtanMagnitude) = N3.frac (452510423450000000000) (5771065314932975198279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P08AtanReduced = N3.frac (452510423450000000000) (5771065314932975198279) := rfl
  have hInt14 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 5771065314932975198279 = (452510423450000000000 : Int) * 5771065314932975198279 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P08AtanMagnitude) = q11EdgeS001G011082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P08AtanIndex_exact : atIdx q11EdgeS001G011082P08AtanReduced = q11EdgeS001G011082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P08AtanReduced = N3.frac (452510423450000000000) (5771065314932975198279) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5771065314932975198279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5771065314932975198278 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 5771065314932975198279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2150981927332975198278 rfl
  have hBridge13 : q11EdgeS001G011082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P08AtanIndex]
theorem q11EdgeS001G011082P08AtanRatio_exact : (q11EdgeS001G011082P08AtanReduced - (q11EdgeS001G011082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P08AtanReduced * ((q11EdgeS001G011082P08AtanIndex : Rat) / 4)) = q11EdgeS001G011082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P08AtanReduced = N3.frac (452510423450000000000) (5771065314932975198279) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 5771065314932975198279) * (5771065314932975198279 : Int) = (452510423450000000000 : Int) * 5771065314932975198279 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P08AtanReduced - ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (5771065314932975198279) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5771065314932975198279 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P08AtanReduced * ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P08AtanReduced * ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (5771065314932975198279 : Int) = (452510423450000000000 : Int) * 5771065314932975198279 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P08AtanReduced - ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P08AtanReduced * ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (5771065314932975198279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P08AtanRatio = N3.frac (452510423450000000000) (5771065314932975198279) := rfl
  have hInt35 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5771065314932975198279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 5771065314932975198279 = (452510423450000000000 : Int) * 5771065314932975198279 := rfl
  have hBridge38 : ((q11EdgeS001G011082P08AtanReduced - ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P08AtanReduced * ((q11EdgeS001G011082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P08AtanDown_exact : rdn q11EdgeS001G011082P08AtanRatio = q11EdgeS001G011082P08AtanDown := by
  have hBridge1 : q11EdgeS001G011082P08AtanRatio = N3.frac (452510423450000000000) (5771065314932975198279) := rfl
  have hInt2 : 0 < (5771065314932975198279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86212933855 : Int) * 5771065314932975198279 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3915207219617063164455 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((86212933855 : Int)+1) * 5771065314932975198279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855858095315912033823 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P08AtanRatio) = N3.frac (86212933855) 1099511627776 := root129_rdn_cert (86212933855 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86212933855 : Int) * 1099511627776 = (86212933855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P08AtanRatio) = q11EdgeS001G011082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P08AtanUp_exact : rup q11EdgeS001G011082P08AtanRatio = q11EdgeS001G011082P08AtanUp := by
  have hBridge1 : q11EdgeS001G011082P08AtanRatio = N3.frac (452510423450000000000) (5771065314932975198279) := rfl
  have hInt2 : 0 < (5771065314932975198279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86212933856 : Int)-1) * 5771065314932975198279 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3915207219617063164454 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (86212933856 : Int) * 5771065314932975198279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855858095315912033824 rfl
  have hBridge5 : (rup q11EdgeS001G011082P08AtanRatio) = N3.frac (86212933856) 1099511627776 := root129_rup_cert (86212933856 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P08AtanUp = N3.frac (2694154183) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86212933856 : Int) * 34359738368 = (2694154183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P08AtanRatio) = q11EdgeS001G011082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P08AtanH0 : Rat := ((1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G011082P08AtanH1 : Rat := ((491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G011082P08AtanH2 : Rat := ((1219073484025377768378999531682941508941829174283933301030255403475249909893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G011082P08AtanH3 : Rat := ((144000255414118006736262782042142479392131868683199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G011082P08AtanH4 : Rat := ((13231289986085941475318711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P08AtanP1 : Rat := ((7432669963886605161025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082P08AtanP2 : Rat := ((55244582792062108468568660295706166179050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082P08AtanP3 : Rat := ((410614751186006840666893380753622252445659149875139463359751890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082P08AtanP4 : Rat := ((3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082P08AtanP5 : Rat := ((22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082P08AtanP6 : Rat := ((168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082P08AtanH6_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 6 0 = q11EdgeS001G011082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P08AtanH5_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 5 1 = q11EdgeS001G011082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7432669963886605161025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH6)) = q11EdgeS001G011082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P08AtanDown ^ 2) 5 0 q11EdgeS001G011082P08AtanH6 q11EdgeS001G011082P08AtanH5 q11EdgeS001G011082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_561ef7dc4ca6b854 : q11EdgeS001G011082P08AtanH4 = N3.frac (13231289986085941475318711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanH4_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 4 2 = q11EdgeS001G011082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH4 = N3.frac (13231289986085941475318711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_561ef7dc4ca6b854
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7432669963886605161025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7432669963886605161025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH5) = N3.frac (-7432669963886605161025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7432669963886605161025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13231289986085941475318711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH5)) = N3.frac (13231289986085941475318711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13231289986085941475318711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13231289986085941475318711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH5)) = q11EdgeS001G011082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P08AtanDown ^ 2) 4 1 q11EdgeS001G011082P08AtanH5 q11EdgeS001G011082P08AtanH4 q11EdgeS001G011082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc44e01c76116d3f : q11EdgeS001G011082P08AtanH3 = N3.frac (144000255414118006736262782042142479392131868683199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanH3_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 3 3 = q11EdgeS001G011082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH3 = N3.frac (144000255414118006736262782042142479392131868683199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc44e01c76116d3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P08AtanH4 = N3.frac (13231289986085941475318711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_561ef7dc4ca6b854
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7432669963886605161025 : Int) * (13231289986085941475318711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-98343811663054595128859485252791364829350438775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH4) = N3.frac (-98343811663054595128859485252791364829350438775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-98343811663054595128859485252791364829350438775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144000255414118006736262782042142479392131868683199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH4)) = N3.frac (144000255414118006736262782042142479392131868683199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144000255414118006736262782042142479392131868683199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144000255414118006736262782042142479392131868683199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH4)) = q11EdgeS001G011082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P08AtanDown ^ 2) 3 2 q11EdgeS001G011082P08AtanH4 q11EdgeS001G011082P08AtanH3 q11EdgeS001G011082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_531edffaf4d6b779 : q11EdgeS001G011082P08AtanH2 = N3.frac (1219073484025377768378999531682941508941829174283933301030255403475249909893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanH2_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 2 4 = q11EdgeS001G011082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH2 = N3.frac (1219073484025377768378999531682941508941829174283933301030255403475249909893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_531edffaf4d6b779
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P08AtanH3 = N3.frac (144000255414118006736262782042142479392131868683199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc44e01c76116d3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7432669963886605161025 : Int) * (144000255414118006736262782042142479392131868683199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1070306373208514404445127266380204505323433250174127389603538804107118975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH3) = N3.frac (-1070306373208514404445127266380204505323433250174127389603538804107118975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1070306373208514404445127266380204505323433250174127389603538804107118975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219073484025377768378999531682941508941829174283933301030255403475249909893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH3)) = N3.frac (1219073484025377768378999531682941508941829174283933301030255403475249909893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219073484025377768378999531682941508941829174283933301030255403475249909893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219073484025377768378999531682941508941829174283933301030255403475249909893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH3)) = q11EdgeS001G011082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P08AtanDown ^ 2) 2 3 q11EdgeS001G011082P08AtanH3 q11EdgeS001G011082P08AtanH2 q11EdgeS001G011082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91df62a50cb7c2fe : q11EdgeS001G011082P08AtanH1 = N3.frac (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanH1_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 1 5 = q11EdgeS001G011082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH1 = N3.frac (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91df62a50cb7c2fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P08AtanH2 = N3.frac (1219073484025377768378999531682941508941829174283933301030255403475249909893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_531edffaf4d6b779
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7432669963886605161025 : Int) * (1219073484025377768378999531682941508941829174283933301030255403475249909893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1812194173697204502272837768130196845202796712751662002497413153011845041915041586984360001104065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH2) = N3.frac (-1812194173697204502272837768130196845202796712751662002497413153011845041915041586984360001104065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1812194173697204502272837768130196845202796712751662002497413153011845041915041586984360001104065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH2)) = N3.frac (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH2)) = q11EdgeS001G011082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P08AtanDown ^ 2) 1 4 q11EdgeS001G011082P08AtanH2 q11EdgeS001G011082P08AtanH1 q11EdgeS001G011082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4de08da238f5cdc6 : q11EdgeS001G011082P08AtanH0 = N3.frac (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanH0_exact : hsum (-q11EdgeS001G011082P08AtanDown ^ 2) 0 6 = q11EdgeS001G011082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge8 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (-7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P08AtanH0 = N3.frac (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4de08da238f5cdc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P08AtanH1 = N3.frac (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91df62a50cb7c2fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7432669963886605161025 : Int) * (491600811124033024530977176357036341628021947951635127855269198253920911613412925468319882081244991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3653906583063892345158080132709202574662635280205757101361417612585177417139232317722963654955627642838756560378029675775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH1) = N3.frac (-3653906583063892345158080132709202574662635280205757101361417612585177417139232317722963654955627642838756560378029675775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3653906583063892345158080132709202574662635280205757101361417612585177417139232317722963654955627642838756560378029675775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH1)) = N3.frac (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P08AtanDown ^ 2)) * q11EdgeS001G011082P08AtanH1)) = q11EdgeS001G011082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P08AtanDown ^ 2) 0 5 q11EdgeS001G011082P08AtanH1 q11EdgeS001G011082P08AtanH0 q11EdgeS001G011082P08AtanH1_exact hBridge33
theorem q11EdgeS001G011082P08AtanP0_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1eeca90f03fb2d9 : q11EdgeS001G011082P08AtanP1 = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanP1_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP1 = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1eeca90f03fb2d9
  have hBridge2 : q11EdgeS001G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge10 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7432669963886605161025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08AtanP0 * (q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7432669963886605161025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7432669963886605161025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P08AtanP0 * (q11EdgeS001G011082P08AtanDown ^ 2)) = q11EdgeS001G011082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08AtanDown ^ 2) 0 q11EdgeS001G011082P08AtanP0 q11EdgeS001G011082P08AtanP1 q11EdgeS001G011082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c026a0e4e9fd34ec : q11EdgeS001G011082P08AtanP2 = N3.frac (55244582792062108468568660295706166179050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanP2_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP2 = N3.frac (55244582792062108468568660295706166179050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c026a0e4e9fd34ec
  have hBridge2 : q11EdgeS001G011082P08AtanP1 = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1eeca90f03fb2d9
  have hBridge3 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge10 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7432669963886605161025 : Int) * (7432669963886605161025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (55244582792062108468568660295706166179050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08AtanP1 * (q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (55244582792062108468568660295706166179050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55244582792062108468568660295706166179050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (55244582792062108468568660295706166179050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P08AtanP1 * (q11EdgeS001G011082P08AtanDown ^ 2)) = q11EdgeS001G011082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08AtanDown ^ 2) 1 q11EdgeS001G011082P08AtanP1 q11EdgeS001G011082P08AtanP2 q11EdgeS001G011082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cfba700888954ef5 : q11EdgeS001G011082P08AtanP3 = N3.frac (410614751186006840666893380753622252445659149875139463359751890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanP3_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP3 = N3.frac (410614751186006840666893380753622252445659149875139463359751890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfba700888954ef5
  have hBridge2 : q11EdgeS001G011082P08AtanP2 = N3.frac (55244582792062108468568660295706166179050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c026a0e4e9fd34ec
  have hBridge3 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge10 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55244582792062108468568660295706166179050625 : Int) * (7432669963886605161025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (410614751186006840666893380753622252445659149875139463359751890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08AtanP2 * (q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (410614751186006840666893380753622252445659149875139463359751890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410614751186006840666893380753622252445659149875139463359751890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (410614751186006840666893380753622252445659149875139463359751890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P08AtanP2 * (q11EdgeS001G011082P08AtanDown ^ 2)) = q11EdgeS001G011082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08AtanDown ^ 2) 2 q11EdgeS001G011082P08AtanP2 q11EdgeS001G011082P08AtanP3 q11EdgeS001G011082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1f85b894d6e8f75d : q11EdgeS001G011082P08AtanP4 = N3.frac (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanP4_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP4 = N3.frac (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f85b894d6e8f75d
  have hBridge2 : q11EdgeS001G011082P08AtanP3 = N3.frac (410614751186006840666893380753622252445659149875139463359751890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfba700888954ef5
  have hBridge3 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge10 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410614751186006840666893380753622252445659149875139463359751890625 : Int) * (7432669963886605161025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08AtanP3 * (q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P08AtanP3 * (q11EdgeS001G011082P08AtanDown ^ 2)) = q11EdgeS001G011082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08AtanDown ^ 2) 3 q11EdgeS001G011082P08AtanP3 q11EdgeS001G011082P08AtanP4 q11EdgeS001G011082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_750c0ebcb305c6a9 : q11EdgeS001G011082P08AtanP5 = N3.frac (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanP5_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP5 = N3.frac (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_750c0ebcb305c6a9
  have hBridge2 : q11EdgeS001G011082P08AtanP4 = N3.frac (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f85b894d6e8f75d
  have hBridge3 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge10 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3051963927869004828131855224347192943430825945994671120387279573137303709366626312890625 : Int) * (7432669963886605161025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08AtanP4 * (q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P08AtanP4 * (q11EdgeS001G011082P08AtanDown ^ 2)) = q11EdgeS001G011082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08AtanDown ^ 2) 4 q11EdgeS001G011082P08AtanP4 q11EdgeS001G011082P08AtanP5 q11EdgeS001G011082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cefc4611973ec932 : q11EdgeS001G011082P08AtanP6 = N3.frac (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanP6_exact : (q11EdgeS001G011082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P08AtanP6 = N3.frac (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cefc4611973ec932
  have hBridge2 : q11EdgeS001G011082P08AtanP5 = N3.frac (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_750c0ebcb305c6a9
  have hBridge3 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86212933855 : Int) * (86212933855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7432669963886605161025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P08AtanDown ^ 2) = (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanDown) := pow_two q11EdgeS001G011082P08AtanDown
  have hBridge10 : (q11EdgeS001G011082P08AtanDown ^ 2) = N3.frac (7432669963886605161025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22684240617537337754468408240222353225118188677192883348363443153023980121720897570144915664698269611337890625 : Int) * (7432669963886605161025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P08AtanP5 * (q11EdgeS001G011082P08AtanDown ^ 2)) = N3.frac (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P08AtanP5 * (q11EdgeS001G011082P08AtanDown ^ 2)) = q11EdgeS001G011082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P08AtanDown ^ 2) 5 q11EdgeS001G011082P08AtanP5 q11EdgeS001G011082P08AtanP6 q11EdgeS001G011082P08AtanP5_exact hBridge19
def q11EdgeS001G011082P08AtanSeries : QI := ⟨((2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Rat) / (9009 * 2 ^ 520)), ((2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G011082P08AtanShifted : QI := ⟨((2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Rat) / (9009 * 2 ^ 520)), ((2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G011082P08AtanPositive : QI := ⟨((4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G011082P08AtanValue : QI := ⟨((1641071927055 : Rat) / 1099511627776), ((1641071927057 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fedb1b5c3ca0b70 : q11EdgeS001G011082P08AtanSeries.lo = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ba9d055094ea3d2 : q11EdgeS001G011082P08AtanSeries.hi = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanSeries_exact : atser q11EdgeS001G011082P08AtanRatio = q11EdgeS001G011082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P08AtanRatio q11EdgeS001G011082P08AtanDown q11EdgeS001G011082P08AtanUp q11EdgeS001G011082P08AtanH0 q11EdgeS001G011082P08AtanP6 q11EdgeS001G011082P08AtanSeries
    q11EdgeS001G011082P08AtanDown_exact q11EdgeS001G011082P08AtanUp_exact q11EdgeS001G011082P08AtanH0_exact q11EdgeS001G011082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08AtanDown = N3.frac (86212933855) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P08AtanUp = N3.frac (2694154183) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G011082P08AtanH0 = N3.frac (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4de08da238f5cdc6
  have hBridge7 : q11EdgeS001G011082P08AtanP6 = N3.frac (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cefc4611973ec932
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86212933855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86212933855 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (86212933855 : Int) * (1785845258931163760286393906065378026335823479150446137290285516470083624640531715560621266168179889542242141616735983233793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (153962959183497769263743953680089519090060797624953384427947634165499832617452808945657515462863642122846527983597202083533384909762015 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanH0) = N3.frac (153962959183497769263743953680089519090060797624953384427947634165499832617452808945657515462863642122846527983597202083533384909762015) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86212933855 : Int) * (168604473891546306164064743738272648258609914468898586967542757216799161356334258850520555708456872183751678129015891558261962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) = N3.frac (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) / (13 : Rat)) = N3.frac (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((153962959183497769263743953680089519090060797624953384427947634165499832617452808945657515462863642122846527983597202083533384909762015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanH0) - ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) / (13 : Rat))) = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((153962959183497769263743953680089519090060797624953384427947634165499832617452808945657515462863642122846527983597202083533384909762015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14535886355268956136992092529845225256275217490354361332935728759816229992833117543550377001611034985697972832282097215156291485451917724609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2419687356075658674260785757334788968061862992390961471638977982846403166802866181379989772899527762250098649084941271649349667388315044248228847873785393457195 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanH0) + ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) / (13 : Rat))) = N3.frac (2419687356075658674260785757334788968061862992390961471638977982846403166802866181379989772899527762250098649084941271649349667388315044248228847873785393457195) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2694154183 : Int) * 1099511627776 - (86212933855 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082P08AtanUp - q11EdgeS001G011082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2419687356075658674260785757334788968061862992390961471638977982846403166802866181379989772899527762250098649084941271649349667388315044248228847873785393457195 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanH0) + ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P08AtanUp - q11EdgeS001G011082P08AtanDown)) = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P08AtanSeries.lo = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fedb1b5c3ca0b70
  have hBridge52 : q11EdgeS001G011082P08AtanSeries.hi = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba9d055094ea3d2
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanH0) - ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) / (13 : Rat))) = q11EdgeS001G011082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanH0) + ((q11EdgeS001G011082P08AtanDown * q11EdgeS001G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P08AtanUp - q11EdgeS001G011082P08AtanDown)) = q11EdgeS001G011082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07cad82d37ce40ae : q11EdgeS001G011082P08AtanShifted.lo = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6909930a3a2b0ff : q11EdgeS001G011082P08AtanShifted.hi = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanShifted_exact : atanS q11EdgeS001G011082P08AtanReduced = q11EdgeS001G011082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P08AtanReduced q11EdgeS001G011082P08AtanRatio q11EdgeS001G011082P08AtanIndex q11EdgeS001G011082P08AtanSeries q11EdgeS001G011082P08AtanShifted
    q11EdgeS001G011082P08AtanIndex_exact q11EdgeS001G011082P08AtanRatio_exact q11EdgeS001G011082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08AtanSeries.lo = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fedb1b5c3ca0b70
  have hBridge5 : q11EdgeS001G011082P08AtanSeries.hi = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba9d055094ea3d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P08AtanSeries.lo) = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P08AtanSeries.hi) = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P08AtanShifted.lo = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07cad82d37ce40ae
  have hBridge17 : q11EdgeS001G011082P08AtanShifted.hi = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6909930a3a2b0ff
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P08AtanSeries.lo) = q11EdgeS001G011082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P08AtanSeries.hi) = q11EdgeS001G011082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_38a7aab421c3ea57 : q11EdgeS001G011082P08AtanPositive.lo = N3.frac (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_289318fc5cf855a9 : q11EdgeS001G011082P08AtanPositive.hi = N3.frac (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P08AtanPositive_exact : atanP q11EdgeS001G011082P08AtanMagnitude = q11EdgeS001G011082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P08AtanMagnitude q11EdgeS001G011082P08AtanReduced q11EdgeS001G011082P08AtanShifted q11EdgeS001G011082P08AtanPositive
    q11EdgeS001G011082P08AtanReduced_exact q11EdgeS001G011082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08AtanMagnitude = N3.frac (5771065314932975198279) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (5771065314932975198279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5318554891482975198278 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P08AtanShifted.lo = N3.frac (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07cad82d37ce40ae
  have hBridge24 : q11EdgeS001G011082P08AtanShifted.hi = N3.frac (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6909930a3a2b0ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2419687356103782506950582531347305777505069627639450592306246707944493311852131155375017041371191599932597648253120152471822419653980135061123556036109761652779 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P08AtanShifted.hi) = N3.frac (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2419687356075638527522297354561583097021616626908756274187536351701595717882805076085219706198612401427574416190451094259004124401574837628230011515819084863445 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P08AtanShifted.lo) = N3.frac (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P08AtanPositive.lo = N3.frac (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38a7aab421c3ea57
  have hBridge46 : q11EdgeS001G011082P08AtanPositive.hi = N3.frac (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_289318fc5cf855a9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P08AtanShifted.hi) = q11EdgeS001G011082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P08AtanShifted.lo) = q11EdgeS001G011082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P08AtanValue_exact : atanI q11EdgeS001G011082P08AtanArgument = q11EdgeS001G011082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P08AtanArgument q11EdgeS001G011082P08AtanMagnitude q11EdgeS001G011082P08AtanPositive q11EdgeS001G011082P08AtanValue
    q11EdgeS001G011082P08AtanMagnitude_exact q11EdgeS001G011082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08AtanArgument = N3.frac (5771065314932975198279) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (5771065314932975198279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771065314932975198279 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P08AtanPositive.lo = N3.frac (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38a7aab421c3ea57
  have hBridge10 : q11EdgeS001G011082P08AtanPositive.hi = N3.frac (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_289318fc5cf855a9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641071927055 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 357520972739605584888289447470613274443423905521969439692587054846477780145392455166433268096737681435425435250926126066070352411887755748809592012662257600112748749737951232 rfl
  have hInt13 : (4401515227167187266419991357089793236469402719208099084131358315849460515811979702453272451311065917874564135622208543794324741364081187084777348859442379540216320646868655557 : Int) * 1099511627776 < ((1641071927055 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2591476625914028625806593150401370801788548913758227629152910138671329157035578851327904758079669373741808378479592741906133474010300394852934078492606580799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P08AtanPositive.lo) = N3.frac (1641071927055) 1099511627776 := root129_rdn_cert (1641071927055 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641071927057 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359633527597612877535863875756407133927507844429095957135135389768559916166292106972109496562349701036699752802277927911436139755071046595476850371973342905878453218101428223 rfl
  have hInt17 : (4401515227169871285468958487949741808417371475071098523070897387198640278657249180540631281908052012057432481032504666195304207938341891607676463896884996470186365598516093499 : Int) * 1099511627776 ≤ (1641071927057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2589364071056021333159018722115576942304464974851101111710361803749247021014679199522228529614057354140534060928240940060767686667117104006266820133295495494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G011082P08AtanPositive.hi) = N3.frac (1641071927057) 1099511627776 := root129_rup_cert (1641071927057 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P08AtanValue.lo = N3.frac (1641071927055) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G011082P08AtanValue.hi = N3.frac (1641071927057) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641071927055 : Int) * 1099511627776 = (1641071927055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P08AtanPositive.lo) = q11EdgeS001G011082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641071927057 : Int) * 1099511627776 = (1641071927057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P08AtanPositive.hi) = q11EdgeS001G011082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P08 : EV := ⟨⟨((-233793090823 : Rat) / 274877906944), ((-467586180635 : Rat) / 549755813888)⟩, ⟨((318688591687 : Rat) / 2199023255552), ((318688595195 : Rat) / 2199023255552)⟩, ⟨((1641071927055 : Rat) / 1099511627776), ((1641071927057 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G011082P08AtU_exact : edge q11EdgeS001G011082P08U q11EdgeS001G011082Y = q11EdgeS001G011082P08 := by
  refine q11Edge082_exact q11EdgeS001G011082P08U q11EdgeS001G011082Y q11EdgeS001G011082P08LogArgument q11EdgeS001G011082P08AtanArgument q11EdgeS001G011082P08LogValue q11EdgeS001G011082P08AtanValue q11EdgeS001G011082P08
    q11EdgeS001G011082P08LogArgument_exact q11EdgeS001G011082P08AtanArgument_exact q11EdgeS001G011082P08LogValue_exact q11EdgeS001G011082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P08U = N3.frac (5771065314932975198279) (5007809373708773605000) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (5771065314932975198279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5771065314932975198279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P08LogValue.lo = N3.frac (318688591687) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082P08LogValue.hi = N3.frac (318688595195) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318688591687 : Int) * (2199023255552 : Int) = (318688591687 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) = N3.frac (318688591687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318688595195 : Int) * (2199023255552 : Int) = (318688595195 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) = N3.frac (318688595195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P08AtanValue.lo = N3.frac (1641071927055) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G011082P08AtanValue.hi = N3.frac (1641071927057) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318688591687 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880334663865 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880334663865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5771065314932975198279 : Int) * (-1880334663865 : Int) * (2202457854431377905842485460992000 : Int) = (-2170306831819491256892065038297667 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2170306831819491256892065038297667) (2202457854431377905842485460992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (1641071927055 : Int) * (8603350993872569944697208832 : Int) = (1160315863474321189749609375 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.lo) = N3.frac (1160315863474321189749609375) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2170306831819491256892065038297667 : Int) * 8603350993872569944697208832 + (1160315863474321189749609375 : Int) * 2202457854431377905842485460992000) * (2202457854431377905842485460992000 : Int) = (-1873265970770065032316165038297667 : Int) * 2202457854431377905842485460992000 * 8603350993872569944697208832 := rfl
  have hBridge57 : ((q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.lo)) = N3.frac (-1873265970770065032316165038297667) (2202457854431377905842485460992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318688595195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880334660357 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880334660357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5771065314932975198279 : Int) * (-1880334660357 : Int) * (11012289272156889529212427304960000 : Int) = (-10851534138852559159675448195925603 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10851534138852559159675448195925603) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (1641071927057 : Int) * (8603350993872569944697208832 : Int) = (1160315863475735284822890625 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.hi) = N3.frac (1160315863475735284822890625) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10851534138852559159675448195925603 : Int) * 8603350993872569944697208832 + (1160315863475735284822890625 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (-9366329833603617995102148195925603 : Int) * 11012289272156889529212427304960000 * 8603350993872569944697208832 := rfl
  have hBridge77 : ((q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.hi)) = N3.frac (-9366329833603617995102148195925603) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2202457854431377905842485460992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-935172363292 : Int) * 2202457854431377905842485460992000 ≤ (-1873265970770065032316165038297667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 836351151346318118509495512465408 rfl
  have hInt80 : (-1873265970770065032316165038297667 : Int) * 1099511627776 < ((-935172363292 : Int)+1) * 2202457854431377905842485460992000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366106703085059787332989948526591 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.lo))) = N3.frac (-935172363292) 1099511627776 := root129_rdn_cert (-935172363292 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-935172361270 : Int)-1) * 11012289272156889529212427304960000 < (-9366329833603617995102148195925603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9835090446632617440336484679811071 rfl
  have hInt84 : (-9366329833603617995102148195925603 : Int) * 1099511627776 ≤ (-935172361270 : Int) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177198825524272088875942625148928 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.hi))) = N3.frac (-935172361270) 1099511627776 := root129_rup_cert (-935172361270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P08.g.lo = N3.frac (-233793090823) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-935172363292 : Int) * 274877906944 = (-233793090823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.lo))) = q11EdgeS001G011082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P08.g.hi = N3.frac (-467586180635) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-935172361270 : Int) * 549755813888 = (-467586180635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P08AtanValue.hi))) = q11EdgeS001G011082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P08.l.lo = N3.frac (318688591687) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318688591687 : Int) * 2199023255552 = (318688591687 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.lo) = q11EdgeS001G011082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P08.l.hi = N3.frac (318688595195) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318688595195 : Int) * 2199023255552 = (318688595195 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P08LogValue.hi) = q11EdgeS001G011082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P08.a.lo = N3.frac (1641071927055) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1641071927055 : Int) * 1099511627776 = (1641071927055 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G011082P08AtanValue.lo = q11EdgeS001G011082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P08.a.hi = N3.frac (1641071927057) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1641071927057 : Int) * 1099511627776 = (1641071927057 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G011082P08AtanValue.hi = q11EdgeS001G011082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P08_exact : edge (q11EdgeS001G011082X - pinnedEdge 8) q11EdgeS001G011082Y = q11EdgeS001G011082P08 := by
  rw [q11EdgeS001G011082P08U_exact]
  exact q11EdgeS001G011082P08AtU_exact

end Li2Lean.P0.Q11Data
end
