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
def q11EdgeS001G011082P04U : Rat := ((8274970001787362000779 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082P04LogArgument : Rat := ((68679894213811632184269566181828709996606841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082P04AtanArgument : Rat := ((8274970001787362000779 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082P04U_exact : q11EdgeS001G011082X - pinnedEdge 4 = q11EdgeS001G011082P04U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (24 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (8274970001787362000779 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 4) = N3.frac (8274970001787362000779) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P04U = N3.frac (8274970001787362000779) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8274970001787362000779 : Int) * 5007809373708773605000 = (8274970001787362000779 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 4) = q11EdgeS001G011082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P04LogArgument_exact : q11EdgeS001G011082P04U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P04LogArgument := by
  have hBridge1 : q11EdgeS001G011082P04U = N3.frac (8274970001787362000779) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8274970001787362000779 : Int) * (8274970001787362000779 : Int) * (25078154723405459334410359353144696025000000 : Int) = (68475128530480733874367066181828709996606841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082P04U * q11EdgeS001G011082P04U) = N3.frac (68475128530480733874367066181828709996606841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04U ^ 2) = (q11EdgeS001G011082P04U * q11EdgeS001G011082P04U) := pow_two q11EdgeS001G011082P04U
  have hBridge8 : (q11EdgeS001G011082P04U ^ 2) = N3.frac (68475128530480733874367066181828709996606841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68475128530480733874367066181828709996606841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (68679894213811632184269566181828709996606841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P04U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (68679894213811632184269566181828709996606841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P04LogArgument = N3.frac (68679894213811632184269566181828709996606841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68679894213811632184269566181828709996606841 : Int) * 25078154723405459334410359353144696025000000 = (68679894213811632184269566181828709996606841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P04U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P04AtanArgument_exact : q11EdgeS001G011082P04U / q11EdgeS001G011082Y = q11EdgeS001G011082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P04U = N3.frac (8274970001787362000779) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8274970001787362000779 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (8274970001787362000779 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P04U / q11EdgeS001G011082Y) = N3.frac (8274970001787362000779) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P04AtanArgument = N3.frac (8274970001787362000779) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8274970001787362000779 : Int) * 452510423450000000000 = (8274970001787362000779 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P04U / q11EdgeS001G011082Y) = q11EdgeS001G011082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P04LogK : Int := 2
def q11EdgeS001G011082P04LogDown : Rat := ((752790058871 : Rat) / 1099511627776)
def q11EdgeS001G011082P04LogUp : Rat := ((94098757359 : Rat) / 137438953472)
def q11EdgeS001G011082P04LogY : Rat := ((-346721568905 : Rat) / 1852301686647)
theorem q11EdgeS001G011082P04LogK_exact : logRed q11EdgeS001G011082P04LogArgument = q11EdgeS001G011082P04LogK := by
  have hBridge1 : q11EdgeS001G011082P04LogArgument = N3.frac (68679894213811632184269566181828709996606841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7462692648696384791900195067058219379365239 : Int) * 68679894213811632184269566181828709996606841 + (20437585911546608150240778478172982728447617 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P04LogArgument.num = (68679894213811632184269566181828709996606841 : Int) ∧ q11EdgeS001G011082P04LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (-7462692648696384791900195067058219379365239) (20437585911546608150240778478172982728447617) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68679894213811632184269566181828709996606841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68679894213811632184269566181828709996606841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68679894213811632184269566181828709996606841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50156309446810918668820718706289392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68679894213811632184269566181828709996606841 : Int) * 1 * (50156309446810918668820718706289392050000000 : Int) = (68679894213811632184269566181828709996606841 : Int) * 25078154723405459334410359353144696025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P04LogArgument / pow2z (1 : Int)) = N3.frac (68679894213811632184269566181828709996606841) (50156309446810918668820718706289392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50156309446810918668820718706289392050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50156309446810918668820718706289392049999999 rfl
  have hInt41 : (4 : Int) * 50156309446810918668820718706289392050000000 < (68679894213811632184269566181828709996606841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5414444854191221877525823720328561789820522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68679894213811632184269566181828709996606841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G011082P04LogDown_exact : rdn (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK) = q11EdgeS001G011082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogArgument = N3.frac (68679894213811632184269566181828709996606841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68679894213811632184269566181828709996606841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (68679894213811632184269566181828709996606841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK) = N3.frac (68679894213811632184269566181828709996606841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100312618893621837337641437412578784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752790058871 : Int) * 100312618893621837337641437412578784100000000 ≤ (68679894213811632184269566181828709996606841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77741668555337520055601322214832433507215616 rfl
  have hInt18 : (68679894213811632184269566181828709996606841 : Int) * 1099511627776 < ((752790058871 : Int)+1) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22570950338284317282040115197746350592784383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK)) = N3.frac (752790058871) 1099511627776 := root129_rdn_cert (752790058871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P04LogDown = N3.frac (752790058871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752790058871 : Int) * 1099511627776 = (752790058871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK)) = q11EdgeS001G011082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P04LogUp_exact : rup (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK) = q11EdgeS001G011082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogArgument = N3.frac (68679894213811632184269566181828709996606841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100312618893621837337641437412578784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68679894213811632184269566181828709996606841 : Int) * 1 * (100312618893621837337641437412578784100000000 : Int) = (68679894213811632184269566181828709996606841 : Int) * 25078154723405459334410359353144696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK) = N3.frac (68679894213811632184269566181828709996606841) (100312618893621837337641437412578784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100312618893621837337641437412578784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752790058872 : Int)-1) * 100312618893621837337641437412578784100000000 < (68679894213811632184269566181828709996606841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77741668555337520055601322214832433507215615 rfl
  have hInt18 : (68679894213811632184269566181828709996606841 : Int) * 1099511627776 ≤ (752790058872 : Int) * 100312618893621837337641437412578784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22570950338284317282040115197746350592784384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK)) = N3.frac (752790058872) 1099511627776 := root129_rup_cert (752790058872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P04LogUp = N3.frac (94098757359) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752790058872 : Int) * 137438953472 = (94098757359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P04LogArgument / pow2z q11EdgeS001G011082P04LogK)) = q11EdgeS001G011082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P04LogY_exact : logCoordinate q11EdgeS001G011082P04LogDown = q11EdgeS001G011082P04LogY := by
  have hBridge1 : q11EdgeS001G011082P04LogDown = N3.frac (752790058871) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752790058871 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346721568905 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P04LogDown - (1 : Rat)) = N3.frac (-346721568905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752790058871 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852301686647 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P04LogDown + (1 : Rat)) = N3.frac (1852301686647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346721568905 : Int) * 1099511627776 * (1852301686647 : Int) = (-346721568905 : Int) * 1099511627776 * (1852301686647 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P04LogDown - (1 : Rat)) / (q11EdgeS001G011082P04LogDown + (1 : Rat))) = N3.frac (-346721568905) (1852301686647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P04LogDown = ((q11EdgeS001G011082P04LogDown - (1 : Rat)) / (q11EdgeS001G011082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P04LogDown = N3.frac (-346721568905) (1852301686647) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt23 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346721568905 : Int) * 1852301686647 = (-346721568905 : Int) * 1852301686647 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P04LogDown = q11EdgeS001G011082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P04LogH0 : Rat := ((12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916 : Rat) / 12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591)
def q11EdgeS001G011082P04LogH1 : Rat := ((1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413 : Rat) / 3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799)
def q11EdgeS001G011082P04LogH2 : Rat := ((1063340355848998850217563391883204929547015244522183452885912096992348629536 : Rat) / 5183341320707351764558360614881316435849268319242937679242334465430273074555)
def q11EdgeS001G011082P04LogH3 : Rat := ((44373670391535674562977908163059754325902045899997 : Rat) / 302145659114224908076268756722270354441492470243279)
def q11EdgeS001G011082P04LogH4 : Rat := ((1437895538481630841674812 : Rat) / 12580412307302843586376233)
def q11EdgeS001G011082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P04LogP1 : Rat := ((120215846343944662899025 : Rat) / 3431021538355320978102609)
def q11EdgeS001G011082P04LogP2 : Rat := ((14451849712190913373480137037023944317345950625 : Rat) / 11771908796658113301672808703465078744473732606881)
def q11EdgeS001G011082P04LogP3 : Rat := ((1737341344386523742232503805317108180872498142905429014686257010640625 : Rat) / 40389672628888455308246965830244024175448844046048865033057151678677452529)
def q11EdgeS001G011082P04LogP4 : Rat := ((208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625 : Rat) / 138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161)
def q11EdgeS001G011082P04LogP5 : Rat := ((25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625 : Rat) / 475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049)
def q11EdgeS001G011082P04LogP6 : Rat := ((3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625 : Rat) / 1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841)
theorem q11EdgeS001G011082P04LogH6_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 6 0 = q11EdgeS001G011082P04LogH6 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P04LogH5_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 5 1 = q11EdgeS001G011082P04LogH5 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120215846343944662899025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3431021538355320978102609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH6)) = q11EdgeS001G011082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 5 0 q11EdgeS001G011082P04LogH6 q11EdgeS001G011082P04LogH5 q11EdgeS001G011082P04LogH6_exact hBridge32
theorem q11EdgeS001G011082P04LogH4_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 4 2 = q11EdgeS001G011082P04LogH4 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH4 = N3.frac (1437895538481630841674812) (12580412307302843586376233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37741236921908530759128699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120215846343944662899025 : Int) * (1 : Int) * (37741236921908530759128699 : Int) = (120215846343944662899025 : Int) * 3431021538355320978102609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH5) = N3.frac (120215846343944662899025) (37741236921908530759128699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37741236921908530759128699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12580412307302843586376233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37741236921908530759128699 + (120215846343944662899025 : Int) * 9) * (12580412307302843586376233 : Int) = (1437895538481630841674812 : Int) * 9 * 37741236921908530759128699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH5)) = N3.frac (1437895538481630841674812) (12580412307302843586376233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12580412307302843586376233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12580412307302843586376233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1437895538481630841674812 : Int) * 12580412307302843586376233 = (1437895538481630841674812 : Int) * 12580412307302843586376233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH5)) = q11EdgeS001G011082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 4 1 q11EdgeS001G011082P04LogH5 q11EdgeS001G011082P04LogH4 q11EdgeS001G011082P04LogH5_exact hBridge32
theorem q11EdgeS001G011082P04LogH3_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 3 3 = q11EdgeS001G011082P04LogH3 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH3 = N3.frac (44373670391535674562977908163059754325902045899997) (302145659114224908076268756722270354441492470243279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P04LogH4 = N3.frac (1437895538481630841674812) (12580412307302843586376233) := rfl
  have hInt19 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12580412307302843586376233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43163665587746415439466965246038622063070352891897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120215846343944662899025 : Int) * (1437895538481630841674812 : Int) * (43163665587746415439466965246038622063070352891897 : Int) = (172857829112751303358706131003018894690241858300 : Int) * 3431021538355320978102609 * 12580412307302843586376233 := rfl
  have hBridge23 : ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH4) = N3.frac (172857829112751303358706131003018894690241858300) (43163665587746415439466965246038622063070352891897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43163665587746415439466965246038622063070352891897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302145659114224908076268756722270354441492470243279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43163665587746415439466965246038622063070352891897 + (172857829112751303358706131003018894690241858300 : Int) * 7) * (302145659114224908076268756722270354441492470243279 : Int) = (44373670391535674562977908163059754325902045899997 : Int) * 7 * 43163665587746415439466965246038622063070352891897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH4)) = N3.frac (44373670391535674562977908163059754325902045899997) (302145659114224908076268756722270354441492470243279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302145659114224908076268756722270354441492470243279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302145659114224908076268756722270354441492470243279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44373670391535674562977908163059754325902045899997 : Int) * 302145659114224908076268756722270354441492470243279 = (44373670391535674562977908163059754325902045899997 : Int) * 302145659114224908076268756722270354441492470243279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH4)) = q11EdgeS001G011082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 3 2 q11EdgeS001G011082P04LogH4 q11EdgeS001G011082P04LogH3 q11EdgeS001G011082P04LogH4_exact hBridge32
theorem q11EdgeS001G011082P04LogH2_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 2 4 = q11EdgeS001G011082P04LogH2 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH2 = N3.frac (1063340355848998850217563391883204929547015244522183452885912096992348629536) (5183341320707351764558360614881316435849268319242937679242334465430273074555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P04LogH3 = N3.frac (44373670391535674562977908163059754325902045899997) (302145659114224908076268756722270354441492470243279) := rfl
  have hInt19 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302145659114224908076268756722270354441492470243279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1036668264141470352911672122976263287169853663848587535848466893086054614911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120215846343944662899025 : Int) * (44373670391535674562977908163059754325902045899997 : Int) * (1036668264141470352911672122976263287169853663848587535848466893086054614911 : Int) = (5334418341505699461178253781388328475432316134719183407489040781258802925 : Int) * 3431021538355320978102609 * 302145659114224908076268756722270354441492470243279 := rfl
  have hBridge23 : ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH3) = N3.frac (5334418341505699461178253781388328475432316134719183407489040781258802925) (1036668264141470352911672122976263287169853663848587535848466893086054614911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1036668264141470352911672122976263287169853663848587535848466893086054614911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5183341320707351764558360614881316435849268319242937679242334465430273074555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1036668264141470352911672122976263287169853663848587535848466893086054614911 + (5334418341505699461178253781388328475432316134719183407489040781258802925 : Int) * 5) * (5183341320707351764558360614881316435849268319242937679242334465430273074555 : Int) = (1063340355848998850217563391883204929547015244522183452885912096992348629536 : Int) * 5 * 1036668264141470352911672122976263287169853663848587535848466893086054614911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH3)) = N3.frac (1063340355848998850217563391883204929547015244522183452885912096992348629536) (5183341320707351764558360614881316435849268319242937679242334465430273074555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5183341320707351764558360614881316435849268319242937679242334465430273074555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5183341320707351764558360614881316435849268319242937679242334465430273074555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063340355848998850217563391883204929547015244522183452885912096992348629536 : Int) * 5183341320707351764558360614881316435849268319242937679242334465430273074555 = (1063340355848998850217563391883204929547015244522183452885912096992348629536 : Int) * 5183341320707351764558360614881316435849268319242937679242334465430273074555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH3)) = q11EdgeS001G011082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 2 3 q11EdgeS001G011082P04LogH3 q11EdgeS001G011082P04LogH2 q11EdgeS001G011082P04LogH3_exact hBridge32
theorem q11EdgeS001G011082P04LogH1_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 1 5 = q11EdgeS001G011082P04LogH1 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH1 = N3.frac (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413) (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P04LogH2 = N3.frac (1063340355848998850217563391883204929547015244522183452885912096992348629536) (5183341320707351764558360614881316435849268319242937679242334465430273074555) := rfl
  have hInt19 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5183341320707351764558360614881316435849268319242937679242334465430273074555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120215846343944662899025 : Int) * (1063340355848998850217563391883204929547015244522183452885912096992348629536 : Int) * (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) = (25566072166011737054268972641496734479710445150542286545583236726592637103822503285293792700120480 : Int) * 3431021538355320978102609 * 5183341320707351764558360614881316435849268319242937679242334465430273074555 := rfl
  have hBridge23 : ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH2) = N3.frac (25566072166011737054268972641496734479710445150542286545583236726592637103822503285293792700120480) (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 + (25566072166011737054268972641496734479710445150542286545583236726592637103822503285293792700120480 : Int) * 3) * (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) = (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413 : Int) * 3 * 3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH2)) = N3.frac (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413) (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413 : Int) * 3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 = (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413 : Int) * 3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH2)) = q11EdgeS001G011082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 1 4 q11EdgeS001G011082P04LogH2 q11EdgeS001G011082P04LogH1 q11EdgeS001G011082P04LogH2_exact hBridge32
theorem q11EdgeS001G011082P04LogH0_exact : hsum (q11EdgeS001G011082P04LogY ^ 2) 0 6 = q11EdgeS001G011082P04LogH0 := by
  have hBridge1 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt2 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge6 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge8 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P04LogH0 = N3.frac (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916) (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P04LogH1 = N3.frac (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413) (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799) := rfl
  have hInt19 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120215846343944662899025 : Int) * (1211176452965614350857965351173368940756918075757833773866653868796033872411079388779379419679921413 : Int) * (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) = (145602602365118214924626166685597384380334770398494301944959290289425419941066680076610181865071696446258699358588754322325 : Int) * 3431021538355320978102609 * 3556831142398807841411089135595616618831622891821874461963211896208323705921770656482256880939402799 := rfl
  have hBridge23 : ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH1) = N3.frac (145602602365118214924626166685597384380334770398494301944959290289425419941066680076610181865071696446258699358588754322325) (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 + (145602602365118214924626166685597384380334770398494301944959290289425419941066680076610181865071696446258699358588754322325 : Int) * 1) * (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) = (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916 : Int) * 1 * 12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH1)) = N3.frac (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916) (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916 : Int) * 12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 = (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916 : Int) * 12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P04LogY ^ 2) * q11EdgeS001G011082P04LogH1)) = q11EdgeS001G011082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 0 5 q11EdgeS001G011082P04LogH1 q11EdgeS001G011082P04LogH0 q11EdgeS001G011082P04LogH1_exact hBridge32
theorem q11EdgeS001G011082P04LogP0_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P04LogP0 := by
  have hBridge1 : q11EdgeS001G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P04LogP1_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P04LogP1 := by
  have hBridge1 : q11EdgeS001G011082P04LogP1 = N3.frac (120215846343944662899025) (3431021538355320978102609) := rfl
  have hBridge2 : q11EdgeS001G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt4 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge8 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge10 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120215846343944662899025 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1 * 3431021538355320978102609 := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogP0 * (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120215846343944662899025 : Int) * 3431021538355320978102609 = (120215846343944662899025 : Int) * 3431021538355320978102609 := rfl
  have hBridge19 : (q11EdgeS001G011082P04LogP0 * (q11EdgeS001G011082P04LogY ^ 2)) = q11EdgeS001G011082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 0 q11EdgeS001G011082P04LogP0 q11EdgeS001G011082P04LogP1 q11EdgeS001G011082P04LogP0_exact hBridge19
theorem q11EdgeS001G011082P04LogP2_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P04LogP2 := by
  have hBridge1 : q11EdgeS001G011082P04LogP2 = N3.frac (14451849712190913373480137037023944317345950625) (11771908796658113301672808703465078744473732606881) := rfl
  have hBridge2 : q11EdgeS001G011082P04LogP1 = N3.frac (120215846343944662899025) (3431021538355320978102609) := rfl
  have hBridge3 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt4 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge8 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge10 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge9.trans hBridge8
  have hInt11 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11771908796658113301672808703465078744473732606881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120215846343944662899025 : Int) * (120215846343944662899025 : Int) * (11771908796658113301672808703465078744473732606881 : Int) = (14451849712190913373480137037023944317345950625 : Int) * 3431021538355320978102609 * 3431021538355320978102609 := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogP1 * (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (14451849712190913373480137037023944317345950625) (11771908796658113301672808703465078744473732606881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11771908796658113301672808703465078744473732606881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11771908796658113301672808703465078744473732606881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14451849712190913373480137037023944317345950625 : Int) * 11771908796658113301672808703465078744473732606881 = (14451849712190913373480137037023944317345950625 : Int) * 11771908796658113301672808703465078744473732606881 := rfl
  have hBridge19 : (q11EdgeS001G011082P04LogP1 * (q11EdgeS001G011082P04LogY ^ 2)) = q11EdgeS001G011082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 1 q11EdgeS001G011082P04LogP1 q11EdgeS001G011082P04LogP2 q11EdgeS001G011082P04LogP1_exact hBridge19
theorem q11EdgeS001G011082P04LogP3_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P04LogP3 := by
  have hBridge1 : q11EdgeS001G011082P04LogP3 = N3.frac (1737341344386523742232503805317108180872498142905429014686257010640625) (40389672628888455308246965830244024175448844046048865033057151678677452529) := rfl
  have hBridge2 : q11EdgeS001G011082P04LogP2 = N3.frac (14451849712190913373480137037023944317345950625) (11771908796658113301672808703465078744473732606881) := rfl
  have hBridge3 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt4 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge8 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge10 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge9.trans hBridge8
  have hInt11 : (11771908796658113301672808703465078744473732606881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40389672628888455308246965830244024175448844046048865033057151678677452529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14451849712190913373480137037023944317345950625 : Int) * (120215846343944662899025 : Int) * (40389672628888455308246965830244024175448844046048865033057151678677452529 : Int) = (1737341344386523742232503805317108180872498142905429014686257010640625 : Int) * 11771908796658113301672808703465078744473732606881 * 3431021538355320978102609 := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogP2 * (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (1737341344386523742232503805317108180872498142905429014686257010640625) (40389672628888455308246965830244024175448844046048865033057151678677452529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40389672628888455308246965830244024175448844046048865033057151678677452529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40389672628888455308246965830244024175448844046048865033057151678677452529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1737341344386523742232503805317108180872498142905429014686257010640625 : Int) * 40389672628888455308246965830244024175448844046048865033057151678677452529 = (1737341344386523742232503805317108180872498142905429014686257010640625 : Int) * 40389672628888455308246965830244024175448844046048865033057151678677452529 := rfl
  have hBridge19 : (q11EdgeS001G011082P04LogP2 * (q11EdgeS001G011082P04LogY ^ 2)) = q11EdgeS001G011082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 2 q11EdgeS001G011082P04LogP2 q11EdgeS001G011082P04LogP3 q11EdgeS001G011082P04LogP2_exact hBridge19
theorem q11EdgeS001G011082P04LogP4_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P04LogP4 := by
  have hBridge1 : q11EdgeS001G011082P04LogP4 = N3.frac (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625) (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161) := rfl
  have hBridge2 : q11EdgeS001G011082P04LogP3 = N3.frac (1737341344386523742232503805317108180872498142905429014686257010640625) (40389672628888455308246965830244024175448844046048865033057151678677452529) := rfl
  have hBridge3 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt4 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge8 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge10 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge9.trans hBridge8
  have hInt11 : (40389672628888455308246965830244024175448844046048865033057151678677452529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1737341344386523742232503805317108180872498142905429014686257010640625 : Int) * (120215846343944662899025 : Int) * (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 : Int) = (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625 : Int) * 40389672628888455308246965830244024175448844046048865033057151678677452529 * 3431021538355320978102609 := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogP3 * (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625) (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625 : Int) * 138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 = (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625 : Int) * 138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 := rfl
  have hBridge19 : (q11EdgeS001G011082P04LogP3 * (q11EdgeS001G011082P04LogY ^ 2)) = q11EdgeS001G011082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 3 q11EdgeS001G011082P04LogP3 q11EdgeS001G011082P04LogP4 q11EdgeS001G011082P04LogP3_exact hBridge19
theorem q11EdgeS001G011082P04LogP5_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P04LogP5 := by
  have hBridge1 : q11EdgeS001G011082P04LogP5 = N3.frac (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625) (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049) := rfl
  have hBridge2 : q11EdgeS001G011082P04LogP4 = N3.frac (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625) (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161) := rfl
  have hBridge3 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt4 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge8 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge10 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge9.trans hBridge8
  have hInt11 : (138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208855960103752585707128181668643612331191692045644468159587934454404759841982378084937890625 : Int) * (120215846343944662899025 : Int) * (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 : Int) = (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625 : Int) * 138577836716836669145886589698530517616816476304748355660904359592532092438510545057750268088548161 * 3431021538355320978102609 := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogP4 * (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625) (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625 : Int) * 475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 = (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625 : Int) * 475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 := rfl
  have hBridge19 : (q11EdgeS001G011082P04LogP4 * (q11EdgeS001G011082P04LogY ^ 2)) = q11EdgeS001G011082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 4 q11EdgeS001G011082P04LogP4 q11EdgeS001G011082P04LogP5 q11EdgeS001G011082P04LogP4_exact hBridge19
theorem q11EdgeS001G011082P04LogP6_exact : (q11EdgeS001G011082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P04LogP6 := by
  have hBridge1 : q11EdgeS001G011082P04LogP6 = N3.frac (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625) (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841) := rfl
  have hBridge2 : q11EdgeS001G011082P04LogP5 = N3.frac (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625) (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049) := rfl
  have hBridge3 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hInt4 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge8 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge10 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge9.trans hBridge8
  have hInt11 : (475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25107796007849757657807320144678085328937378213801702508921812666483568793202680206485710036258221289819880869140625 : Int) * (120215846343944662899025 : Int) * (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 : Int) = (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625 : Int) * 475463542514153431553287000955883874406742626959688237431908015914552810553628540748328720843338851796107438424919296252049 * 3431021538355320978102609 := rfl
  have hBridge15 : (q11EdgeS001G011082P04LogP5 * (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625) (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625 : Int) * 1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 = (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625 : Int) * 1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 := rfl
  have hBridge19 : (q11EdgeS001G011082P04LogP5 * (q11EdgeS001G011082P04LogY ^ 2)) = q11EdgeS001G011082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04LogY ^ 2) 5 q11EdgeS001G011082P04LogP5 q11EdgeS001G011082P04LogP6 q11EdgeS001G011082P04LogP5_exact hBridge19
def q11EdgeS001G011082P04LogPositive : QI := ⟨((1107713278249 : Rat) / 1099511627776), ((553856639915 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082P04LogPositive_exact : logPos q11EdgeS001G011082P04LogArgument q11EdgeS001G011082P04LogK = q11EdgeS001G011082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P04LogArgument q11EdgeS001G011082P04LogK q11EdgeS001G011082P04LogDown q11EdgeS001G011082P04LogUp q11EdgeS001G011082P04LogY q11EdgeS001G011082P04LogH0 q11EdgeS001G011082P04LogP6 q11EdgeS001G011082P04LogPositive
    q11EdgeS001G011082P04LogDown_exact q11EdgeS001G011082P04LogUp_exact q11EdgeS001G011082P04LogY_exact q11EdgeS001G011082P04LogH0_exact q11EdgeS001G011082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04LogDown = N3.frac (752790058871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P04LogUp = N3.frac (94098757359) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G011082P04LogY = N3.frac (-346721568905) (1852301686647) := rfl
  have hBridge7 : q11EdgeS001G011082P04LogH0 = N3.frac (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916) (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591) := rfl
  have hBridge8 : q11EdgeS001G011082P04LogP6 = N3.frac (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625) (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752790058871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752790058870 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852301686647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852301686646 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346721568905 : Int) * 1 < (0 : Int) * 1852301686647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346721568904 rfl
  have hBridge16 : q11EdgeS001G011082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082P04LogY) = N3.frac (346721568905) (1852301686647) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346721568905) (1852301686647))
  have hInt18 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346721568905 : Int) * (12349166860228389624792325857886616827486728862363825729363931698762947557484199225950380683510768892546349618931517358124916 : Int) * (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) = (-4281722508448020097329619506250447854028772359225131463803068326314351024813159230369102580268860053886539700306584588161311624491336980 : Int) * 1852301686647 * 12203564257863271409867699691201019443106394091965331427418972408473522137543132545873770501645697196100090919572928603802591 := rfl
  have hBridge22 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0) = N3.frac (-4281722508448020097329619506250447854028772359225131463803068326314351024813159230369102580268860053886539700306584588161311624491336980) (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4281722508448020097329619506250447854028772359225131463803068326314351024813159230369102580268860053886539700306584588161311624491336980 : Int) * (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) = (-8563445016896040194659239012500895708057544718450262927606136652628702049626318460738205160537720107773079400613169176322623248982673960 : Int) * 1 * 22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) = N3.frac (-8563445016896040194659239012500895708057544718450262927606136652628702049626318460738205160537720107773079400613169176322623248982673960) (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3021707262354425680980268317541588832768159395453078550441366788446985270954547882125610368210758361286571149604280800031598241897669996562368000512770664735127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346721568905 : Int) * (3018354946914773691785656046538897192075716353331881575110475010673578507658501680107368494342330065697565297898305888840906894472900390625 : Int) * (3021707262354425680980268317541588832768159395453078550441366788446985270954547882125610368210758361286571149604280800031598241897669996562368000512770664735127 : Int) = (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * 1852301686647 * 1631325655068781264474196909750468926669003744511105048868741256346785875623382346042566842602991408237824013120511009210746687696054329253048495841 := rfl
  have hBridge32 : ((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) = N3.frac (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625) (3021707262354425680980268317541588832768159395453078550441366788446985270954547882125610368210758361286571149604280800031598241897669996562368000512770664735127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852301686647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346721568905 : Int) * (-346721568905 : Int) * (3431021538355320978102609 : Int) = (120215846343944662899025 : Int) * 1852301686647 * 1852301686647 := rfl
  have hBridge37 : (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) = N3.frac (120215846343944662899025) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082P04LogY ^ 2) = (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogY) := pow_two q11EdgeS001G011082P04LogY
  have hBridge39 : (q11EdgeS001G011082P04LogY ^ 2) = N3.frac (120215846343944662899025) (3431021538355320978102609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3431021538355320978102609 - (120215846343944662899025 : Int) * 1) * (3431021538355320978102609 : Int) = (3310805692011376315203584 : Int) * 1 * 3431021538355320978102609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2)) = N3.frac (3310805692011376315203584) (3431021538355320978102609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3021707262354425680980268317541588832768159395453078550441366788446985270954547882125610368210758361286571149604280800031598241897669996562368000512770664735127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3431021538355320978102609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2915832935455938589226059719298707004503945355133022138562271815097268093187794284914497210622148227475667539528335837681294160579477649053390011015455993495552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3310805692011376315203584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * 3431021538355320978102609 * (2915832935455938589226059719298707004503945355133022138562271815097268093187794284914497210622148227475667539528335837681294160579477649053390011015455993495552 : Int) = (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * 3021707262354425680980268317541588832768159395453078550441366788446985270954547882125610368210758361286571149604280800031598241897669996562368000512770664735127 * (3310805692011376315203584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))) = N3.frac (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625) (2915832935455938589226059719298707004503945355133022138562271815097268093187794284914497210622148227475667539528335837681294160579477649053390011015455993495552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2915832935455938589226059719298707004503945355133022138562271815097268093187794284914497210622148227475667539528335837681294160579477649053390011015455993495552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * (1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 : Int) = (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * 1 * 2915832935455938589226059719298707004503945355133022138562271815097268093187794284914497210622148227475667539528335837681294160579477649053390011015455993495552 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2)))) = N3.frac (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625) (1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G011082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G011082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G011082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((94098757359 : Int) * 1099511627776 - (752790058871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082P04LogUp - q11EdgeS001G011082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752790058871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752790058871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752790058871 : Int) = (1 : Int) * 1099511627776 * (752790058871 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082P04LogUp - q11EdgeS001G011082P04LogDown) / q11EdgeS001G011082P04LogDown) = N3.frac (1) (752790058871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8563445016896040194659239012500895708057544718450262927606136652628702049626318460738205160537720107773079400613169176322623248982673960 : Int) * 1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 - (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * 22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377) * (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) = (-42527853838331514476116340811103440707648234414765837491014405674370192233074560171960184772421485285323894067938091140096023228123929760561091196181345363912085 : Int) * 22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 * 1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) = N3.frac (-42527853838331514476116340811103440707648234414765837491014405674370192233074560171960184772421485285323894067938091140096023228123929760561091196181345363912085) (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42527853838331514476116340811103440707648234414765837491014405674370192233074560171960184772421485285323894067938091140096023228123929760561091196181345363912085 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752) * (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 : Int) = (53928829327913366730781391815542804553364431893247947950757098118213593396324367742463588080653263135460949631744487384559085440088742778875524230971921183904721837651347309159 : Int) * 112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogK : Rat) * L2.lo)) = N3.frac (53928829327913366730781391815542804553364431893247947950757098118213593396324367742463588080653263135460949631744487384559085440088742778875524230971921183904721837651347309159) (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8563445016896040194659239012500895708057544718450262927606136652628702049626318460738205160537720107773079400613169176322623248982673960 : Int) * 1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 + (1046528762706458323738941575430666129544991507578995303877966494400539761006044260488405233209340296532011563325984316920519770394675296443287353515625 : Int) * 22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377) * (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) = (-42527853677166085019321758955306438091325650464837145323849128877163352095391436977029368657207079371085488402008310387894438422363885119781095543915092922505835 : Int) * 22604682657945182464811073777137729379591814433617659434058518654143060890011837135433864200555720205546437120954984877744850127128702377 * 1457916467727969294613029859649353502251972677566511069281135907548634046593897142457248605311074113737833769764167918840647080289738824526695005507727996747776 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) = N3.frac (-42527853677166085019321758955306438091325650464837145323849128877163352095391436977029368657207079371085488402008310387894438422363885119781095543915092922505835) (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752790058871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42527853677166085019321758955306438091325650464837145323849128877163352095391436977029368657207079371085488402008310387894438422363885119781095543915092922505835 : Int) * 752790058871 + (1 : Int) * 112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752) * (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) = (-42527853677016960350774175600558867557911583663931347876955015171838786786714700391156056667114944813114607884926380129599927743828580892665412903389577459964523 : Int) * 112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 * 752790058871 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogUp - q11EdgeS001G011082P04LogDown) / q11EdgeS001G011082P04LogDown)) = N3.frac (-42527853677016960350774175600558867557911583663931347876955015171838786786714700391156056667114944813114607884926380129599927743828580892665412903389577459964523) (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42527853677016960350774175600558867557911583663931347876955015171838786786714700391156056667114944813114607884926380129599927743828580892665412903389577459964523 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752) * (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 : Int) = (53928829404834140296820803525602294958021346293930630967250988067476521477373883805470283708095623361208869891329685035474098698469170486260176341623122280880369301854318820761 : Int) * 112259568015053635685203299193000219673401896172621352334647464881244821587730079969208142608952706757813200271840929750729825182309889488555515424095055749578752 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogUp - q11EdgeS001G011082P04LogDown) / q11EdgeS001G011082P04LogDown)) + ((q11EdgeS001G011082P04LogK : Rat) * L2.hi)) = N3.frac (53928829404834140296820803525602294958021346293930630967250988067476521477373883805470283708095623361208869891329685035474098698469170486260176341623122280880369301854318820761) (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107713278249 : Int) * 53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 ≤ (53928829327913366730781391815542804553364431893247947950757098118213593396324367742463588080653263135460949631744487384559085440088742778875524230971921183904721837651347309159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36154429062886593044538305545511780265489215356881159389808079584275994800545121970708297584393059961709080704515848106254984801696370254450272386341777584526884652929603600384 rfl
  have hInt115 : (53928829327913366730781391815542804553364431893247947950757098118213593396324367742463588080653263135460949631744487384559085440088742778875524230971921183904721837651347309159 : Int) * 1099511627776 < ((1107713278249 : Int)+1) * 53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17375104330522008566219188042459058125529602627042443827625594694576859731567991417929313141464058052537478568174414569378362319690105064723309416071712591473115347070396399615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogK : Rat) * L2.lo))) = N3.frac (1107713278249) 1099511627776 := root129_rdn_cert (1107713278249 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107713279830 : Int)-1) * 53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 < (53928829404834140296820803525602294958021346293930630967250988067476521477373883805470283708095623361208869891329685035474098698469170486260176341623122280880369301854318820761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34776620862401850744644485172964005963869089877814870316890824803539298955376854039414498157601229115314565566158464164052275016656023901767210078238273501862781830599893057535 rfl
  have hInt119 : (53928829404834140296820803525602294958021346293930630967250988067476521477373883805470283708095623361208869891329685035474098698469170486260176341623122280880369301854318820761 : Int) * 1099511627776 ≤ (1107713279830 : Int) * 53529533393408601610757493587970838391018817983923603217433674278852854532113113388637610725857118014246559272690262675633347121386475319173581802413490176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18752912531006750866113008415006832427149728106108732900542849475313555576736259349223112568255888898931993706531798511581072104730451417406371724175216674137218169400106942464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogUp - q11EdgeS001G011082P04LogDown) / q11EdgeS001G011082P04LogDown)) + ((q11EdgeS001G011082P04LogK : Rat) * L2.hi))) = N3.frac (1107713279830) 1099511627776 := root129_rup_cert (1107713279830 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082P04LogPositive.lo = N3.frac (1107713278249) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G011082P04LogPositive.hi = N3.frac (553856639915) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107713278249 : Int) * 1099511627776 = (1107713278249 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogK : Rat) * L2.lo))) = q11EdgeS001G011082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107713279830 : Int) * 549755813888 = (553856639915 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082P04LogY * q11EdgeS001G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P04LogY) * q11EdgeS001G011082P04LogP6) / ((1 : Rat) - (q11EdgeS001G011082P04LogY ^ 2))))) + ((q11EdgeS001G011082P04LogUp - q11EdgeS001G011082P04LogDown) / q11EdgeS001G011082P04LogDown)) + ((q11EdgeS001G011082P04LogK : Rat) * L2.hi))) = q11EdgeS001G011082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082P04LogValue : QI := ⟨((1107713278249 : Rat) / 1099511627776), ((553856639915 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082P04LogValue_exact : logI q11EdgeS001G011082P04LogArgument = q11EdgeS001G011082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P04LogArgument q11EdgeS001G011082P04LogK q11EdgeS001G011082P04LogPositive q11EdgeS001G011082P04LogValue q11EdgeS001G011082P04LogK_exact q11EdgeS001G011082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04LogArgument = N3.frac (68679894213811632184269566181828709996606841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (68679894213811632184269566181828709996606841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68679894213811632184269566181828709996606840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P04LogPositive.lo = N3.frac (1107713278249) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082P04LogPositive.hi = N3.frac (553856639915) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G011082P04LogValue.lo = N3.frac (1107713278249) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082P04LogValue.hi = N3.frac (553856639915) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107713278249 : Int) * 1099511627776 = (1107713278249 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082P04LogPositive.lo = q11EdgeS001G011082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (553856639915 : Int) * 549755813888 = (553856639915 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G011082P04LogPositive.hi = q11EdgeS001G011082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P04AtanMagnitude : Rat := ((8274970001787362000779 : Rat) / 452510423450000000000)
def q11EdgeS001G011082P04AtanReduced : Rat := ((452510423450000000000 : Rat) / 8274970001787362000779)
def q11EdgeS001G011082P04AtanRatio : Rat := ((452510423450000000000 : Rat) / 8274970001787362000779)
def q11EdgeS001G011082P04AtanDown : Rat := ((15031488699 : Rat) / 274877906944)
def q11EdgeS001G011082P04AtanUp : Rat := ((60125954797 : Rat) / 1099511627776)
def q11EdgeS001G011082P04AtanIndex : Nat := 0
theorem q11EdgeS001G011082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P04AtanArgument = q11EdgeS001G011082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P04AtanArgument = N3.frac (8274970001787362000779) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (8274970001787362000779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8274970001787362000779 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P04AtanMagnitude = N3.frac (8274970001787362000779) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8274970001787362000779 : Int) * 452510423450000000000 = (8274970001787362000779 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P04AtanArgument = q11EdgeS001G011082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P04AtanMagnitude = q11EdgeS001G011082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P04AtanMagnitude = N3.frac (8274970001787362000779) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (8274970001787362000779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7822459578337362000778 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (8274970001787362000779 : Int) = (452510423450000000000 : Int) * 1 * (8274970001787362000779 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P04AtanMagnitude) = N3.frac (452510423450000000000) (8274970001787362000779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P04AtanReduced = N3.frac (452510423450000000000) (8274970001787362000779) := rfl
  have hInt14 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 8274970001787362000779 = (452510423450000000000 : Int) * 8274970001787362000779 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P04AtanMagnitude) = q11EdgeS001G011082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P04AtanIndex_exact : atIdx q11EdgeS001G011082P04AtanReduced = q11EdgeS001G011082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P04AtanReduced = N3.frac (452510423450000000000) (8274970001787362000779) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8274970001787362000779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8274970001787362000778 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 8274970001787362000779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4654886614187362000778 rfl
  have hBridge13 : q11EdgeS001G011082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P04AtanIndex]
theorem q11EdgeS001G011082P04AtanRatio_exact : (q11EdgeS001G011082P04AtanReduced - (q11EdgeS001G011082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P04AtanReduced * ((q11EdgeS001G011082P04AtanIndex : Rat) / 4)) = q11EdgeS001G011082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P04AtanReduced = N3.frac (452510423450000000000) (8274970001787362000779) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 8274970001787362000779) * (8274970001787362000779 : Int) = (452510423450000000000 : Int) * 8274970001787362000779 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P04AtanReduced - ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (8274970001787362000779) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8274970001787362000779 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P04AtanReduced * ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P04AtanReduced * ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (8274970001787362000779 : Int) = (452510423450000000000 : Int) * 8274970001787362000779 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P04AtanReduced - ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P04AtanReduced * ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (8274970001787362000779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P04AtanRatio = N3.frac (452510423450000000000) (8274970001787362000779) := rfl
  have hInt35 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8274970001787362000779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 8274970001787362000779 = (452510423450000000000 : Int) * 8274970001787362000779 := rfl
  have hBridge38 : ((q11EdgeS001G011082P04AtanReduced - ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P04AtanReduced * ((q11EdgeS001G011082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P04AtanDown_exact : rdn q11EdgeS001G011082P04AtanRatio = q11EdgeS001G011082P04AtanDown := by
  have hBridge1 : q11EdgeS001G011082P04AtanRatio = N3.frac (452510423450000000000) (8274970001787362000779) := rfl
  have hInt2 : 0 < (8274970001787362000779 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60125954796 : Int) * 8274970001787362000779 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7393574884273729213916 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((60125954796 : Int)+1) * 8274970001787362000779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881395117513632786862 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P04AtanRatio) = N3.frac (60125954796) 1099511627776 := root129_rdn_cert (60125954796 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60125954796 : Int) * 274877906944 = (15031488699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P04AtanRatio) = q11EdgeS001G011082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P04AtanUp_exact : rup q11EdgeS001G011082P04AtanRatio = q11EdgeS001G011082P04AtanUp := by
  have hBridge1 : q11EdgeS001G011082P04AtanRatio = N3.frac (452510423450000000000) (8274970001787362000779) := rfl
  have hInt2 : 0 < (8274970001787362000779 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60125954797 : Int)-1) * 8274970001787362000779 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7393574884273729213915 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (60125954797 : Int) * 8274970001787362000779 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881395117513632786863 rfl
  have hBridge5 : (rup q11EdgeS001G011082P04AtanRatio) = N3.frac (60125954797) 1099511627776 := root129_rup_cert (60125954797 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P04AtanUp = N3.frac (60125954797) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60125954797 : Int) * 1099511627776 = (60125954797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P04AtanRatio) = q11EdgeS001G011082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P04AtanH0 : Rat := ((947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G011082P04AtanH1 : Rat := ((12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G011082P04AtanH2 : Rat := ((33143873208071700541855069697983957004950538003450079368977286621696837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G011082P04AtanH3 : Rat := ((62653195644319784816255678049316331899228434455 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G011082P04AtanH4 : Rat := ((829102990112484075197087 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G011082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P04AtanP1 : Rat := ((225945652508164712601 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G011082P04AtanP2 : Rat := ((51051437887340318882282496836856928185201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G011082P04AtanP3 : Rat := ((11534850444935150157633325757086354825516509191440362666417801 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G011082P04AtanP4 : Rat := ((2606249310364966561330352121049788891044272145071291956429295334962663879355410401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G011082P04AtanP5 : Rat := ((588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G011082P04AtanP6 : Rat := ((133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G011082P04AtanH6_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 6 0 = q11EdgeS001G011082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P04AtanH5_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 5 1 = q11EdgeS001G011082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-225945652508164712601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH6)) = q11EdgeS001G011082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P04AtanDown ^ 2) 5 0 q11EdgeS001G011082P04AtanH6 q11EdgeS001G011082P04AtanH5 q11EdgeS001G011082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57eb1b766c8d0d7d : q11EdgeS001G011082P04AtanH4 = N3.frac (829102990112484075197087) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanH4_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 4 2 = q11EdgeS001G011082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH4 = N3.frac (829102990112484075197087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_57eb1b766c8d0d7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225945652508164712601 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-225945652508164712601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH5) = N3.frac (-225945652508164712601) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-225945652508164712601 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829102990112484075197087 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH5)) = N3.frac (829102990112484075197087) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829102990112484075197087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829102990112484075197087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH5)) = q11EdgeS001G011082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P04AtanDown ^ 2) 4 1 q11EdgeS001G011082P04AtanH5 q11EdgeS001G011082P04AtanH4 q11EdgeS001G011082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_76655244a2e4fb1f : q11EdgeS001G011082P04AtanH3 = N3.frac (62653195644319784816255678049316331899228434455) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanH3_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 3 3 = q11EdgeS001G011082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH3 = N3.frac (62653195644319784816255678049316331899228434455) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76655244a2e4fb1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P04AtanH4 = N3.frac (829102990112484075197087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_57eb1b766c8d0d7d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225945652508164712601 : Int) * (829102990112484075197087 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-20814690677492850044129229494493443087488143 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH4) = N3.frac (-20814690677492850044129229494493443087488143) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-20814690677492850044129229494493443087488143 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62653195644319784816255678049316331899228434455 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH4)) = N3.frac (62653195644319784816255678049316331899228434455) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62653195644319784816255678049316331899228434455 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62653195644319784816255678049316331899228434455 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH4)) = q11EdgeS001G011082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P04AtanDown ^ 2) 3 2 q11EdgeS001G011082P04AtanH4 q11EdgeS001G011082P04AtanH3 q11EdgeS001G011082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_054cf16d90cd3049 : q11EdgeS001G011082P04AtanH2 = N3.frac (33143873208071700541855069697983957004950538003450079368977286621696837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanH2_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 2 4 = q11EdgeS001G011082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH2 = N3.frac (33143873208071700541855069697983957004950538003450079368977286621696837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_054cf16d90cd3049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P04AtanH3 = N3.frac (62653195644319784816255678049316331899228434455) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76655244a2e4fb1f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-225945652508164712601 : Int) * (62653195644319784816255678049316331899228434455 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-14156217171577537034938577844845596994084785023981185548472241067455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH3) = N3.frac (-14156217171577537034938577844845596994084785023981185548472241067455) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-14156217171577537034938577844845596994084785023981185548472241067455 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33143873208071700541855069697983957004950538003450079368977286621696837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH3)) = N3.frac (33143873208071700541855069697983957004950538003450079368977286621696837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33143873208071700541855069697983957004950538003450079368977286621696837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33143873208071700541855069697983957004950538003450079368977286621696837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH3)) = q11EdgeS001G011082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P04AtanDown ^ 2) 2 3 q11EdgeS001G011082P04AtanH3 q11EdgeS001G011082P04AtanH2 q11EdgeS001G011082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3571ba48116f9f62 : q11EdgeS001G011082P04AtanH1 = N3.frac (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanH1_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 1 5 = q11EdgeS001G011082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH1 = N3.frac (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3571ba48116f9f62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P04AtanH2 = N3.frac (33143873208071700541855069697983957004950538003450079368977286621696837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_054cf16d90cd3049
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-225945652508164712601 : Int) * (33143873208071700541855069697983957004950538003450079368977286621696837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-7488714058645638844941936591669545715494357917469737311218859527917151473714099385055743037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH2) = N3.frac (-7488714058645638844941936591669545715494357917469737311218859527917151473714099385055743037) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-7488714058645638844941936591669545715494357917469737311218859527917151473714099385055743037 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH2)) = N3.frac (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH2)) = q11EdgeS001G011082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P04AtanDown ^ 2) 1 4 q11EdgeS001G011082P04AtanH2 q11EdgeS001G011082P04AtanH1 q11EdgeS001G011082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e7c35937c5bf2222 : q11EdgeS001G011082P04AtanH0 = N3.frac (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanH0_exact : hsum (-q11EdgeS001G011082P04AtanDown ^ 2) 0 6 = q11EdgeS001G011082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge8 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (-225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P04AtanH0 = N3.frac (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e7c35937c5bf2222
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P04AtanH1 = N3.frac (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3571ba48116f9f62
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-225945652508164712601 : Int) * (12525675472044497374878799630826760834930562231229758091984968589439237352121011811934560607049 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-943373972545536002921388607317765315834465359254678137306678343250888160924046003180151294292751451216090393241483 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH1) = N3.frac (-943373972545536002921388607317765315834465359254678137306678343250888160924046003180151294292751451216090393241483) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-943373972545536002921388607317765315834465359254678137306678343250888160924046003180151294292751451216090393241483 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH1)) = N3.frac (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P04AtanDown ^ 2)) * q11EdgeS001G011082P04AtanH1)) = q11EdgeS001G011082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P04AtanDown ^ 2) 0 5 q11EdgeS001G011082P04AtanH1 q11EdgeS001G011082P04AtanH0 q11EdgeS001G011082P04AtanH1_exact hBridge33
theorem q11EdgeS001G011082P04AtanP0_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab189e751cde3238 : q11EdgeS001G011082P04AtanP1 = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanP1_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP1 = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ab189e751cde3238
  have hBridge2 : q11EdgeS001G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge10 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (225945652508164712601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04AtanP0 * (q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225945652508164712601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (225945652508164712601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P04AtanP0 * (q11EdgeS001G011082P04AtanDown ^ 2)) = q11EdgeS001G011082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04AtanDown ^ 2) 0 q11EdgeS001G011082P04AtanP0 q11EdgeS001G011082P04AtanP1 q11EdgeS001G011082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b043c9d643056a64 : q11EdgeS001G011082P04AtanP2 = N3.frac (51051437887340318882282496836856928185201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanP2_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP2 = N3.frac (51051437887340318882282496836856928185201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b043c9d643056a64
  have hBridge2 : q11EdgeS001G011082P04AtanP1 = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ab189e751cde3238
  have hBridge3 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge10 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225945652508164712601 : Int) * (225945652508164712601 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (51051437887340318882282496836856928185201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04AtanP1 * (q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (51051437887340318882282496836856928185201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51051437887340318882282496836856928185201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (51051437887340318882282496836856928185201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P04AtanP1 * (q11EdgeS001G011082P04AtanDown ^ 2)) = q11EdgeS001G011082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04AtanDown ^ 2) 1 q11EdgeS001G011082P04AtanP1 q11EdgeS001G011082P04AtanP2 q11EdgeS001G011082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5edc861758c75497 : q11EdgeS001G011082P04AtanP3 = N3.frac (11534850444935150157633325757086354825516509191440362666417801) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanP3_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP3 = N3.frac (11534850444935150157633325757086354825516509191440362666417801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5edc861758c75497
  have hBridge2 : q11EdgeS001G011082P04AtanP2 = N3.frac (51051437887340318882282496836856928185201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b043c9d643056a64
  have hBridge3 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge10 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51051437887340318882282496836856928185201 : Int) * (225945652508164712601 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (11534850444935150157633325757086354825516509191440362666417801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04AtanP2 * (q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (11534850444935150157633325757086354825516509191440362666417801) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11534850444935150157633325757086354825516509191440362666417801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (11534850444935150157633325757086354825516509191440362666417801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P04AtanP2 * (q11EdgeS001G011082P04AtanDown ^ 2)) = q11EdgeS001G011082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04AtanDown ^ 2) 2 q11EdgeS001G011082P04AtanP2 q11EdgeS001G011082P04AtanP3 q11EdgeS001G011082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9cf728a15088f053 : q11EdgeS001G011082P04AtanP4 = N3.frac (2606249310364966561330352121049788891044272145071291956429295334962663879355410401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanP4_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP4 = N3.frac (2606249310364966561330352121049788891044272145071291956429295334962663879355410401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cf728a15088f053
  have hBridge2 : q11EdgeS001G011082P04AtanP3 = N3.frac (11534850444935150157633325757086354825516509191440362666417801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5edc861758c75497
  have hBridge3 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge10 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11534850444935150157633325757086354825516509191440362666417801 : Int) * (225945652508164712601 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2606249310364966561330352121049788891044272145071291956429295334962663879355410401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04AtanP3 * (q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (2606249310364966561330352121049788891044272145071291956429295334962663879355410401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2606249310364966561330352121049788891044272145071291956429295334962663879355410401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2606249310364966561330352121049788891044272145071291956429295334962663879355410401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P04AtanP3 * (q11EdgeS001G011082P04AtanDown ^ 2)) = q11EdgeS001G011082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04AtanDown ^ 2) 3 q11EdgeS001G011082P04AtanP3 q11EdgeS001G011082P04AtanP4 q11EdgeS001G011082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a9d8048db50dd47 : q11EdgeS001G011082P04AtanP5 = N3.frac (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanP5_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP5 = N3.frac (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a9d8048db50dd47
  have hBridge2 : q11EdgeS001G011082P04AtanP4 = N3.frac (2606249310364966561330352121049788891044272145071291956429295334962663879355410401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cf728a15088f053
  have hBridge3 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge10 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2606249310364966561330352121049788891044272145071291956429295334962663879355410401 : Int) * (225945652508164712601 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04AtanP4 * (q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P04AtanP4 * (q11EdgeS001G011082P04AtanDown ^ 2)) = q11EdgeS001G011082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04AtanDown ^ 2) 4 q11EdgeS001G011082P04AtanP4 q11EdgeS001G011082P04AtanP5 q11EdgeS001G011082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b767f27c4cff241e : q11EdgeS001G011082P04AtanP6 = N3.frac (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanP6_exact : (q11EdgeS001G011082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P04AtanP6 = N3.frac (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b767f27c4cff241e
  have hBridge2 : q11EdgeS001G011082P04AtanP5 = N3.frac (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0a9d8048db50dd47
  have hBridge3 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15031488699 : Int) * (15031488699 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225945652508164712601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P04AtanDown ^ 2) = (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanDown) := pow_two q11EdgeS001G011082P04AtanDown
  have hBridge10 : (q11EdgeS001G011082P04AtanDown ^ 2) = N3.frac (225945652508164712601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588870701029366659426152080437591101260751764912806704945155582053353363946059660099532315558571163001 : Int) * (225945652508164712601 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P04AtanP5 * (q11EdgeS001G011082P04AtanDown ^ 2)) = N3.frac (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P04AtanP5 * (q11EdgeS001G011082P04AtanDown ^ 2)) = q11EdgeS001G011082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P04AtanDown ^ 2) 5 q11EdgeS001G011082P04AtanP5 q11EdgeS001G011082P04AtanP6 q11EdgeS001G011082P04AtanP5_exact hBridge19
def q11EdgeS001G011082P04AtanSeries : QI := ⟨((13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Rat) / (5005 * 2 ^ 494)), ((13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G011082P04AtanShifted : QI := ⟨((13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Rat) / (5005 * 2 ^ 494)), ((13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G011082P04AtanPositive : QI := ⟨((7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G011082P04AtanValue : QI := ⟨((104190168559 : Rat) / 68719476736), ((833521348473 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6d13d062d55bda17 : q11EdgeS001G011082P04AtanSeries.lo = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19c22a6409d954ce : q11EdgeS001G011082P04AtanSeries.hi = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanSeries_exact : atser q11EdgeS001G011082P04AtanRatio = q11EdgeS001G011082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P04AtanRatio q11EdgeS001G011082P04AtanDown q11EdgeS001G011082P04AtanUp q11EdgeS001G011082P04AtanH0 q11EdgeS001G011082P04AtanP6 q11EdgeS001G011082P04AtanSeries
    q11EdgeS001G011082P04AtanDown_exact q11EdgeS001G011082P04AtanUp_exact q11EdgeS001G011082P04AtanH0_exact q11EdgeS001G011082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04AtanDown = N3.frac (15031488699) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G011082P04AtanUp = N3.frac (60125954797) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082P04AtanH0 = N3.frac (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e7c35937c5bf2222
  have hBridge7 : q11EdgeS001G011082P04AtanP6 = N3.frac (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b767f27c4cff241e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15031488699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15031488699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15031488699 : Int) * (947167400128196620042543013802387941868896760836320132310199131696411791965727584333975630463875531155693395623516277 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (14237336071088198645419482211191995367416190600108851857566943010534226549783173179228724131059145174309427685823820976368053623 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanH0) = N3.frac (14237336071088198645419482211191995367416190600108851857566943010534226549783173179228724131059145174309427685823820976368053623) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15031488699 : Int) * (133052774787020631558841381013969986222645295822299843476924737271205216424558928370033176374829691802992577480609489675601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) = N3.frac (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) / (13 : Rat)) = N3.frac (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14237336071088198645419482211191995367416190600108851857566943010534226549783173179228724131059145174309427685823820976368053623 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanH0) - ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) / (13 : Rat))) = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14237336071088198645419482211191995367416190600108851857566943010534226549783173179228724131059145174309427685823820976368053623 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1999981280581692755156566972245043009030878462038412009412863055565665308795606717853704180933326300386335862780663435690953607533099 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13984655082831245991521919509846783021289323498779389432971943614115314760906783295350612819279739715594737870672072462906530192623441931160794680529579 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanH0) + ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) / (13 : Rat))) = N3.frac (13984655082831245991521919509846783021289323498779389432971943614115314760906783295350612819279739715594737870672072462906530192623441931160794680529579) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60125954797 : Int) * 274877906944 - (15031488699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G011082P04AtanUp - q11EdgeS001G011082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((13984655082831245991521919509846783021289323498779389432971943614115314760906783295350612819279739715594737870672072462906530192623441931160794680529579 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanH0) + ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P04AtanUp - q11EdgeS001G011082P04AtanDown)) = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P04AtanSeries.lo = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d13d062d55bda17
  have hBridge52 : q11EdgeS001G011082P04AtanSeries.hi = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19c22a6409d954ce
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanH0) - ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) / (13 : Rat))) = q11EdgeS001G011082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanH0) + ((q11EdgeS001G011082P04AtanDown * q11EdgeS001G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P04AtanUp - q11EdgeS001G011082P04AtanDown)) = q11EdgeS001G011082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0400876be6b830f : q11EdgeS001G011082P04AtanShifted.lo = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_140bb5c2ee9f0dc1 : q11EdgeS001G011082P04AtanShifted.hi = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanShifted_exact : atanS q11EdgeS001G011082P04AtanReduced = q11EdgeS001G011082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P04AtanReduced q11EdgeS001G011082P04AtanRatio q11EdgeS001G011082P04AtanIndex q11EdgeS001G011082P04AtanSeries q11EdgeS001G011082P04AtanShifted
    q11EdgeS001G011082P04AtanIndex_exact q11EdgeS001G011082P04AtanRatio_exact q11EdgeS001G011082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04AtanSeries.lo = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d13d062d55bda17
  have hBridge5 : q11EdgeS001G011082P04AtanSeries.hi = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19c22a6409d954ce
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P04AtanSeries.lo) = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P04AtanSeries.hi) = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P04AtanShifted.lo = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f0400876be6b830f
  have hBridge17 : q11EdgeS001G011082P04AtanShifted.hi = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_140bb5c2ee9f0dc1
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P04AtanSeries.lo) = q11EdgeS001G011082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P04AtanSeries.hi) = q11EdgeS001G011082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_371aa9e2a2624ab7 : q11EdgeS001G011082P04AtanPositive.lo = N3.frac (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f9355fe63d7c020 : q11EdgeS001G011082P04AtanPositive.hi = N3.frac (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P04AtanPositive_exact : atanP q11EdgeS001G011082P04AtanMagnitude = q11EdgeS001G011082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P04AtanMagnitude q11EdgeS001G011082P04AtanReduced q11EdgeS001G011082P04AtanShifted q11EdgeS001G011082P04AtanPositive
    q11EdgeS001G011082P04AtanReduced_exact q11EdgeS001G011082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04AtanMagnitude = N3.frac (8274970001787362000779) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (8274970001787362000779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7822459578337362000778 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P04AtanShifted.lo = N3.frac (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f0400876be6b830f
  have hBridge24 : q11EdgeS001G011082P04AtanShifted.hi = N3.frac (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_140bb5c2ee9f0dc1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13984655083064066971688288309027542423432009111223547833627305335184681701508325672119096442079585232959370615992495913827449374739111734754472527139499 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P04AtanShifted.hi) = N3.frac (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13984655082831244451536333461943361550732754870096272479195527844538067513002230509788325046662566968242518552010821165427915851512596449126516880043349 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P04AtanShifted.lo) = N3.frac (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P04AtanPositive.lo = N3.frac (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_371aa9e2a2624ab7
  have hBridge46 : q11EdgeS001G011082P04AtanPositive.hi = N3.frac (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f9355fe63d7c020
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P04AtanShifted.hi) = q11EdgeS001G011082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P04AtanShifted.lo) = q11EdgeS001G011082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P04AtanValue_exact : atanI q11EdgeS001G011082P04AtanArgument = q11EdgeS001G011082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P04AtanArgument q11EdgeS001G011082P04AtanMagnitude q11EdgeS001G011082P04AtanPositive q11EdgeS001G011082P04AtanValue
    q11EdgeS001G011082P04AtanMagnitude_exact q11EdgeS001G011082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04AtanArgument = N3.frac (8274970001787362000779) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (8274970001787362000779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8274970001787362000779 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P04AtanPositive.lo = N3.frac (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_371aa9e2a2624ab7
  have hBridge10 : q11EdgeS001G011082P04AtanPositive.hi = N3.frac (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f9355fe63d7c020
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1667042696944 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3903618740954606525327276125431278359533296792854358789168510771668798963734358395590767952797130438695460555034379141993531965447578945713949807405709442032894738432 rfl
  have hInt13 : (7402849477422239605719421711651951741291333930070350634611596511259999370633834631540558733091123647844863295063934501599526448870618892870097079017221861992771400257 : Int) * 1099511627776 < ((1667042696944 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 978991101024000074068003291792095815551619989657572651472139410495259021513431269628648311525612472446706254422695904128879634013307888022919670994290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P04AtanPositive.lo) = N3.frac (1667042696944) 1099511627776 := root129_rdn_cert (1667042696944 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1667042696946 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3903651063635555516399916956984966533741961598529228001999114518246655807540559252994499614906497269316406027368533148975795282648291797556449010038469607343075098623 rfl
  have hInt17 : (7402849477426680342898832678935197223184704183989492014047807866768449343627330530048325193736833922325990666302190877219376334798292819538620278354708600543779966399 : Int) * 1099511627776 ≤ (1667042696946 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 978958778343051082995362460238407641342955183982703438641535663917402177707230412224916649416245641825760782088541897146616316812595036180420468361530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G011082P04AtanPositive.hi) = N3.frac (1667042696946) 1099511627776 := root129_rup_cert (1667042696946 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P04AtanValue.lo = N3.frac (104190168559) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G011082P04AtanValue.hi = N3.frac (833521348473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667042696944 : Int) * 68719476736 = (104190168559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P04AtanPositive.lo) = q11EdgeS001G011082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667042696946 : Int) * 549755813888 = (833521348473 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P04AtanPositive.hi) = q11EdgeS001G011082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P04 : EV := ⟨⟨((-751011906615 : Rat) / 1099511627776), ((-187752976327 : Rat) / 274877906944)⟩, ⟨((1107713278249 : Rat) / 2199023255552), ((553856639915 : Rat) / 1099511627776)⟩, ⟨((104190168559 : Rat) / 68719476736), ((833521348473 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G011082P04AtU_exact : edge q11EdgeS001G011082P04U q11EdgeS001G011082Y = q11EdgeS001G011082P04 := by
  refine q11Edge082_exact q11EdgeS001G011082P04U q11EdgeS001G011082Y q11EdgeS001G011082P04LogArgument q11EdgeS001G011082P04AtanArgument q11EdgeS001G011082P04LogValue q11EdgeS001G011082P04AtanValue q11EdgeS001G011082P04
    q11EdgeS001G011082P04LogArgument_exact q11EdgeS001G011082P04AtanArgument_exact q11EdgeS001G011082P04LogValue_exact q11EdgeS001G011082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P04U = N3.frac (8274970001787362000779) (5007809373708773605000) := rfl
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
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (8274970001787362000779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8274970001787362000779 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P04LogValue.lo = N3.frac (1107713278249) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082P04LogValue.hi = N3.frac (553856639915) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107713278249 : Int) * (2199023255552 : Int) = (1107713278249 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) = N3.frac (1107713278249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (553856639915 : Int) * (1099511627776 : Int) = (553856639915 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) = N3.frac (553856639915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P04AtanValue.lo = N3.frac (104190168559) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G011082P04AtanValue.hi = N3.frac (833521348473) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107713278249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091309977303 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091309977303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8274970001787362000779 : Int) * (-1091309977303 : Int) * (11012289272156889529212427304960000 : Int) = (-9030557324833571894502375158319037 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9030557324833571894502375158319037) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537709437117035621543575552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (104190168559 : Int) * (537709437117035621543575552 : Int) = (73667402021812447357109375 : Int) * 1001561874741754721 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.lo) = N3.frac (73667402021812447357109375) (537709437117035621543575552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537709437117035621543575552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9030557324833571894502375158319037 : Int) * 537709437117035621543575552 + (73667402021812447357109375 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (-7521848931426852972628775158319037 : Int) * 11012289272156889529212427304960000 * 537709437117035621543575552 := rfl
  have hBridge57 : ((q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.lo)) = N3.frac (-7521848931426852972628775158319037) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((553856639915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545654987861 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545654987861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8274970001787362000779 : Int) * (-545654987861 : Int) * (5506144636078444764606213652480000 : Int) = (-4515278655875422160838277917543719 : Int) * 5007809373708773605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4515278655875422160838277917543719) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (833521348473 : Int) * (4301675496936284972348604416 : Int) = (589339216175206626393515625 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.hi) = N3.frac (589339216175206626393515625) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4515278655875422160838277917543719 : Int) * 4301675496936284972348604416 + (589339216175206626393515625 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (-3760924459171157679054577917543719 : Int) * 5506144636078444764606213652480000 * 4301675496936284972348604416 := rfl
  have hBridge77 : ((q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.hi)) = N3.frac (-3760924459171157679054577917543719) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-751011906615 : Int) * 11012289272156889529212427304960000 ≤ (-7521848931426852972628775158319037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150924529665821549619166511628288 rfl
  have hInt80 : (-7521848931426852972628775158319037 : Int) * 1099511627776 < ((-751011906615 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10861364742491067979593260793331711 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.lo))) = N3.frac (-751011906615) 1099511627776 := root129_rdn_cert (-751011906615 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-751011905308 : Int)-1) * 5506144636078444764606213652480000 < (-3760924459171157679054577917543719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2351193164767375386214007681581055 rfl
  have hInt84 : (-3760924459171157679054577917543719 : Int) * 1099511627776 ≤ (-751011905308 : Int) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3154951471311069378392205970898944 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.hi))) = N3.frac (-751011905308) 1099511627776 := root129_rup_cert (-751011905308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P04.g.lo = N3.frac (-751011906615) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-751011906615 : Int) * 1099511627776 = (-751011906615 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.lo))) = q11EdgeS001G011082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P04.g.hi = N3.frac (-187752976327) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-751011905308 : Int) * 274877906944 = (-187752976327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P04AtanValue.hi))) = q11EdgeS001G011082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P04.l.lo = N3.frac (1107713278249) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107713278249 : Int) * 2199023255552 = (1107713278249 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.lo) = q11EdgeS001G011082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P04.l.hi = N3.frac (553856639915) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (553856639915 : Int) * 1099511627776 = (553856639915 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P04LogValue.hi) = q11EdgeS001G011082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P04.a.lo = N3.frac (104190168559) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104190168559 : Int) * 68719476736 = (104190168559 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G011082P04AtanValue.lo = q11EdgeS001G011082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P04.a.hi = N3.frac (833521348473) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (833521348473 : Int) * 549755813888 = (833521348473 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G011082P04AtanValue.hi = q11EdgeS001G011082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P04_exact : edge (q11EdgeS001G011082X - pinnedEdge 4) q11EdgeS001G011082Y = q11EdgeS001G011082P04 := by
  rw [q11EdgeS001G011082P04U_exact]
  exact q11EdgeS001G011082P04AtU_exact

end Li2Lean.P0.Q11Data
end
