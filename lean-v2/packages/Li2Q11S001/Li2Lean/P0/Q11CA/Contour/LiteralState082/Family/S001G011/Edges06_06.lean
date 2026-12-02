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
def q11EdgeS001G011082P06U : Rat := ((7023017658360168599529 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082P06LogArgument : Rat := ((49527542712969644142730816386250681179021841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082P06AtanArgument : Rat := ((7023017658360168599529 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082P06U_exact : q11EdgeS001G011082X - pinnedEdge 6 = q11EdgeS001G011082P06U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (32 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (7023017658360168599529 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 6) = N3.frac (7023017658360168599529) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P06U = N3.frac (7023017658360168599529) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7023017658360168599529 : Int) * 5007809373708773605000 = (7023017658360168599529 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 6) = q11EdgeS001G011082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P06LogArgument_exact : q11EdgeS001G011082P06U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P06LogArgument := by
  have hBridge1 : q11EdgeS001G011082P06U = N3.frac (7023017658360168599529) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7023017658360168599529 : Int) * (7023017658360168599529 : Int) * (25078154723405459334410359353144696025000000 : Int) = (49322777029638745832828316386250681179021841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082P06U * q11EdgeS001G011082P06U) = N3.frac (49322777029638745832828316386250681179021841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06U ^ 2) = (q11EdgeS001G011082P06U * q11EdgeS001G011082P06U) := pow_two q11EdgeS001G011082P06U
  have hBridge8 : (q11EdgeS001G011082P06U ^ 2) = N3.frac (49322777029638745832828316386250681179021841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49322777029638745832828316386250681179021841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (49527542712969644142730816386250681179021841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P06U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (49527542712969644142730816386250681179021841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P06LogArgument = N3.frac (49527542712969644142730816386250681179021841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49527542712969644142730816386250681179021841 : Int) * 25078154723405459334410359353144696025000000 = (49527542712969644142730816386250681179021841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P06U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P06AtanArgument_exact : q11EdgeS001G011082P06U / q11EdgeS001G011082Y = q11EdgeS001G011082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P06U = N3.frac (7023017658360168599529) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7023017658360168599529 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (7023017658360168599529 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P06U / q11EdgeS001G011082Y) = N3.frac (7023017658360168599529) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P06AtanArgument = N3.frac (7023017658360168599529) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7023017658360168599529 : Int) * 452510423450000000000 = (7023017658360168599529 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P06U / q11EdgeS001G011082Y) = q11EdgeS001G011082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P06LogK : Int := 1
def q11EdgeS001G011082P06LogDown : Rat := ((1085727991327 : Rat) / 1099511627776)
def q11EdgeS001G011082P06LogUp : Rat := ((33928999729 : Rat) / 34359738368)
def q11EdgeS001G011082P06LogY : Rat := ((-13783636449 : Rat) / 2185239619103)
theorem q11EdgeS001G011082P06LogK_exact : logRed q11EdgeS001G011082P06LogArgument = q11EdgeS001G011082P06LogK := by
  have hBridge1 : q11EdgeS001G011082P06LogArgument = N3.frac (49527542712969644142730816386250681179021841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5930146420546409433959500359181313818419761 : Int) * 49527542712969644142730816386250681179021841 + (-11711610498345825903267163771238643906612733 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P06LogArgument.num = (49527542712969644142730816386250681179021841 : Int) ∧ q11EdgeS001G011082P06LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (5930146420546409433959500359181313818419761) (-11711610498345825903267163771238643906612733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49527542712969644142730816386250681179021841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49527542712969644142730816386250681179021841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49527542712969644142730816386250681179021841 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49527542712969644142730816386250681179021841 : Int) * 1 * (50156309446810918668820718706289392050000000 : Int) = (49527542712969644142730816386250681179021841 : Int) * 25078154723405459334410359353144696025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P06LogArgument / pow2z (1 : Int)) = N3.frac (49527542712969644142730816386250681179021841) (50156309446810918668820718706289392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50156309446810918668820718706289392050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50156309446810918668820718706289392049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49527542712969644142730816386250681179021841 : Int) * 3 ≤ (4 : Int) * 50156309446810918668820718706289392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52042609648334742247090425666405524662934477 rfl
  have hBridge42 : (q11EdgeS001G011082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50156309446810918668820718706289392050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50156309446810918668820718706289392049999999 rfl
  have hInt45 : (2 : Int) * 50156309446810918668820718706289392050000000 ≤ (49527542712969644142730816386250681179021841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48270009245287095090551011746173259437065523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49527542712969644142730816386250681179021841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G011082P06LogDown_exact : rdn (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK) = q11EdgeS001G011082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogArgument = N3.frac (49527542712969644142730816386250681179021841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50156309446810918668820718706289392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49527542712969644142730816386250681179021841 : Int) * 1 * (50156309446810918668820718706289392050000000 : Int) = (49527542712969644142730816386250681179021841 : Int) * 25078154723405459334410359353144696025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK) = N3.frac (49527542712969644142730816386250681179021841) (50156309446810918668820718706289392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50156309446810918668820718706289392050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085727991327 : Int) * 50156309446810918668820718706289392050000000 ≤ (49527542712969644142730816386250681179021841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21167305979140337783784696720608511016255616 rfl
  have hInt18 : (49527542712969644142730816386250681179021841 : Int) * 1099511627776 < ((1085727991327 : Int)+1) * 50156309446810918668820718706289392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28989003467670580885036021985680881033744383 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK)) = N3.frac (1085727991327) 1099511627776 := root129_rdn_cert (1085727991327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P06LogDown = N3.frac (1085727991327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085727991327 : Int) * 1099511627776 = (1085727991327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK)) = q11EdgeS001G011082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P06LogUp_exact : rup (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK) = q11EdgeS001G011082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogArgument = N3.frac (49527542712969644142730816386250681179021841) (25078154723405459334410359353144696025000000) := rfl
  have hInt10 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50156309446810918668820718706289392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49527542712969644142730816386250681179021841 : Int) * 1 * (50156309446810918668820718706289392050000000 : Int) = (49527542712969644142730816386250681179021841 : Int) * 25078154723405459334410359353144696025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK) = N3.frac (49527542712969644142730816386250681179021841) (50156309446810918668820718706289392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50156309446810918668820718706289392050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085727991328 : Int)-1) * 50156309446810918668820718706289392050000000 < (49527542712969644142730816386250681179021841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21167305979140337783784696720608511016255615 rfl
  have hInt18 : (49527542712969644142730816386250681179021841 : Int) * 1099511627776 ≤ (1085727991328 : Int) * 50156309446810918668820718706289392050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28989003467670580885036021985680881033744384 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK)) = N3.frac (1085727991328) 1099511627776 := root129_rup_cert (1085727991328 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P06LogUp = N3.frac (33928999729) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085727991328 : Int) * 34359738368 = (33928999729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P06LogArgument / pow2z q11EdgeS001G011082P06LogK)) = q11EdgeS001G011082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P06LogY_exact : logCoordinate q11EdgeS001G011082P06LogDown = q11EdgeS001G011082P06LogY := by
  have hBridge1 : q11EdgeS001G011082P06LogDown = N3.frac (1085727991327) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085727991327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13783636449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P06LogDown - (1 : Rat)) = N3.frac (-13783636449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085727991327 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185239619103 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P06LogDown + (1 : Rat)) = N3.frac (2185239619103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13783636449 : Int) * 1099511627776 * (2185239619103 : Int) = (-13783636449 : Int) * 1099511627776 * (2185239619103 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P06LogDown - (1 : Rat)) / (q11EdgeS001G011082P06LogDown + (1 : Rat))) = N3.frac (-13783636449) (2185239619103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P06LogDown = ((q11EdgeS001G011082P06LogDown - (1 : Rat)) / (q11EdgeS001G011082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P06LogDown = N3.frac (-13783636449) (2185239619103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt23 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13783636449 : Int) * 2185239619103 = (-13783636449 : Int) * 2185239619103 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P06LogDown = q11EdgeS001G011082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P06LogH0 : Rat := ((86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188 : Rat) / 86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715)
def q11EdgeS001G011082P06LogH1 : Rat := ((18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019 : Rat) / 54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905)
def q11EdgeS001G011082P06LogH2 : Rat := ((762262890023924012935998311465179792600436726221801810732661558850490839328 : Rat) / 3811206137931158070254888424630871903606553906303626998968582313043707948515)
def q11EdgeS001G011082P06LogH3 : Rat := ((22803930176126941365263124712216380193496377569925 : Rat) / 159622571613815643189266597322620649124793074220167)
def q11EdgeS001G011082P06LogH4 : Rat := ((4775427638143226687248828 : Rat) / 42977449736076820702721481)
def q11EdgeS001G011082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P06LogP1 : Rat := ((189988633758201329601 : Rat) / 4775272192897424522524609)
def q11EdgeS001G011082P06LogP2 : Rat := ((36095680957307957874222107074724238819201 : Rat) / 22803224516259377598466656760374378446399010602881)
def q11EdgeS001G011082P06LogP3 : Rat := ((6857769109650863571229434239359786092869238675373856448468801 : Rat) / 108891603940890230578711097846596340103044397322960771399102351801248798529)
def q11EdgeS001G011082P06LogP4 : Rat := ((1302898183771764334201329061103372765466221606309415379283892420122985658766278401 : Rat) / 519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161)
def q11EdgeS001G011082P06LogP5 : Rat := ((247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001 : Rat) / 2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049)
def q11EdgeS001G011082P06LogP6 : Rat := ((47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601 : Rat) / 11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841)
theorem q11EdgeS001G011082P06LogH6_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 6 0 = q11EdgeS001G011082P06LogH6 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P06LogH5_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 5 1 = q11EdgeS001G011082P06LogH5 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (189988633758201329601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4775272192897424522524609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH6)) = q11EdgeS001G011082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 5 0 q11EdgeS001G011082P06LogH6 q11EdgeS001G011082P06LogH5 q11EdgeS001G011082P06LogH6_exact hBridge32
theorem q11EdgeS001G011082P06LogH4_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 4 2 = q11EdgeS001G011082P06LogH4 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH4 = N3.frac (4775427638143226687248828) (42977449736076820702721481) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (189988633758201329601 : Int) * (1 : Int) * (4775272192897424522524609 : Int) = (17271693978018302691 : Int) * 4775272192897424522524609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH5) = N3.frac (17271693978018302691) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42977449736076820702721481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4775272192897424522524609 + (17271693978018302691 : Int) * 9) * (42977449736076820702721481 : Int) = (4775427638143226687248828 : Int) * 9 * 4775272192897424522524609 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH5)) = N3.frac (4775427638143226687248828) (42977449736076820702721481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42977449736076820702721481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42977449736076820702721481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4775427638143226687248828 : Int) * 42977449736076820702721481 = (4775427638143226687248828 : Int) * 42977449736076820702721481 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH5)) = q11EdgeS001G011082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 4 1 q11EdgeS001G011082P06LogH5 q11EdgeS001G011082P06LogH4 q11EdgeS001G011082P06LogH5_exact hBridge32
theorem q11EdgeS001G011082P06LogH3_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 3 3 = q11EdgeS001G011082P06LogH3 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH3 = N3.frac (22803930176126941365263124712216380193496377569925) (159622571613815643189266597322620649124793074220167) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P06LogH4 = N3.frac (4775427638143226687248828) (42977449736076820702721481) := rfl
  have hInt19 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42977449736076820702721481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22803224516259377598466656760374378446399010602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (189988633758201329601 : Int) * (4775427638143226687248828 : Int) * (22803224516259377598466656760374378446399010602881 : Int) = (100808552509109542352564548857392442480995292 : Int) * 4775272192897424522524609 * 42977449736076820702721481 := rfl
  have hBridge23 : ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH4) = N3.frac (100808552509109542352564548857392442480995292) (22803224516259377598466656760374378446399010602881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22803224516259377598466656760374378446399010602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159622571613815643189266597322620649124793074220167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22803224516259377598466656760374378446399010602881 + (100808552509109542352564548857392442480995292 : Int) * 7) * (159622571613815643189266597322620649124793074220167 : Int) = (22803930176126941365263124712216380193496377569925 : Int) * 7 * 22803224516259377598466656760374378446399010602881 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH4)) = N3.frac (22803930176126941365263124712216380193496377569925) (159622571613815643189266597322620649124793074220167) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159622571613815643189266597322620649124793074220167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159622571613815643189266597322620649124793074220167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22803930176126941365263124712216380193496377569925 : Int) * 159622571613815643189266597322620649124793074220167 = (22803930176126941365263124712216380193496377569925 : Int) * 159622571613815643189266597322620649124793074220167 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH4)) = q11EdgeS001G011082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 3 2 q11EdgeS001G011082P06LogH4 q11EdgeS001G011082P06LogH3 q11EdgeS001G011082P06LogH4_exact hBridge32
theorem q11EdgeS001G011082P06LogH2_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 2 4 = q11EdgeS001G011082P06LogH2 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH2 = N3.frac (762262890023924012935998311465179792600436726221801810732661558850490839328) (3811206137931158070254888424630871903606553906303626998968582313043707948515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P06LogH3 = N3.frac (22803930176126941365263124712216380193496377569925) (159622571613815643189266597322620649124793074220167) := rfl
  have hInt19 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159622571613815643189266597322620649124793074220167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (762241227586231614050977684926174380721310781260725399793716462608741589703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (189988633758201329601 : Int) * (22803930176126941365263124712216380193496377569925 : Int) * (762241227586231614050977684926174380721310781260725399793716462608741589703 : Int) = (4332487538479777004125307801082375825188992215282187789019248349849925 : Int) * 4775272192897424522524609 * 159622571613815643189266597322620649124793074220167 := rfl
  have hBridge23 : ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH3) = N3.frac (4332487538479777004125307801082375825188992215282187789019248349849925) (762241227586231614050977684926174380721310781260725399793716462608741589703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (762241227586231614050977684926174380721310781260725399793716462608741589703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3811206137931158070254888424630871903606553906303626998968582313043707948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 762241227586231614050977684926174380721310781260725399793716462608741589703 + (4332487538479777004125307801082375825188992215282187789019248349849925 : Int) * 5) * (3811206137931158070254888424630871903606553906303626998968582313043707948515 : Int) = (762262890023924012935998311465179792600436726221801810732661558850490839328 : Int) * 5 * 762241227586231614050977684926174380721310781260725399793716462608741589703 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH3)) = N3.frac (762262890023924012935998311465179792600436726221801810732661558850490839328) (3811206137931158070254888424630871903606553906303626998968582313043707948515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3811206137931158070254888424630871903606553906303626998968582313043707948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3811206137931158070254888424630871903606553906303626998968582313043707948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (762262890023924012935998311465179792600436726221801810732661558850490839328 : Int) * 3811206137931158070254888424630871903606553906303626998968582313043707948515 = (762262890023924012935998311465179792600436726221801810732661558850490839328 : Int) * 3811206137931158070254888424630871903606553906303626998968582313043707948515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH3)) = q11EdgeS001G011082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 2 3 q11EdgeS001G011082P06LogH3 q11EdgeS001G011082P06LogH2 q11EdgeS001G011082P06LogH3_exact hBridge32
theorem q11EdgeS001G011082P06LogH1_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 1 5 = q11EdgeS001G011082P06LogH1 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH1 = N3.frac (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019) (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P06LogH2 = N3.frac (762262890023924012935998311465179792600436726221801810732661558850490839328) (3811206137931158070254888424630871903606553906303626998968582313043707948515) := rfl
  have hInt19 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3811206137931158070254888424630871903606553906303626998968582313043707948515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18199546691862645391820279687121353032722521383815202310825979685788371378715860164347221067992505635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (189988633758201329601 : Int) * (762262890023924012935998311465179792600436726221801810732661558850490839328 : Int) * (18199546691862645391820279687121353032722521383815202310825979685788371378715860164347221067992505635 : Int) = (144821285040223397235224660993043179364570729982043927972664852149067151820932822173960061348128 : Int) * 4775272192897424522524609 * 3811206137931158070254888424630871903606553906303626998968582313043707948515 := rfl
  have hBridge23 : ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH2) = N3.frac (144821285040223397235224660993043179364570729982043927972664852149067151820932822173960061348128) (18199546691862645391820279687121353032722521383815202310825979685788371378715860164347221067992505635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18199546691862645391820279687121353032722521383815202310825979685788371378715860164347221067992505635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18199546691862645391820279687121353032722521383815202310825979685788371378715860164347221067992505635 + (144821285040223397235224660993043179364570729982043927972664852149067151820932822173960061348128 : Int) * 3) * (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 : Int) = (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019 : Int) * 3 * 18199546691862645391820279687121353032722521383815202310825979685788371378715860164347221067992505635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH2)) = N3.frac (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019) (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019 : Int) * 54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 = (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019 : Int) * 54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH2)) = q11EdgeS001G011082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 1 4 q11EdgeS001G011082P06LogH2 q11EdgeS001G011082P06LogH1 q11EdgeS001G011082P06LogH2_exact hBridge32
theorem q11EdgeS001G011082P06LogH0_exact : hsum (q11EdgeS001G011082P06LogY ^ 2) 0 6 = q11EdgeS001G011082P06LogH0 := by
  have hBridge1 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt2 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge6 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge8 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P06LogH0 = N3.frac (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188) (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P06LogH1 = N3.frac (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019) (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905) := rfl
  have hInt19 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (189988633758201329601 : Int) * (18199981155717766062011985361104332162260615096005148442609897680344818580171322962813742948176550019 : Int) * (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) = (1152596518066609472971268393362394851957627068978775851080243075095593971493252562381172980371338388062943963298293937473 : Int) * 4775272192897424522524609 * 54598640075587936175460839061364059098167564151445606932477939057365114136147580493041663203977516905 := rfl
  have hBridge23 : ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH1) = N3.frac (1152596518066609472971268393362394851957627068978775851080243075095593971493252562381172980371338388062943963298293937473) (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 + (1152596518066609472971268393362394851957627068978775851080243075095593971493252562381172980371338388062943963298293937473 : Int) * 1) * (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) = (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188 : Int) * 1 * 86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH1)) = N3.frac (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188) (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188 : Int) * 86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 = (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188 : Int) * 86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P06LogY ^ 2) * q11EdgeS001G011082P06LogH1)) = q11EdgeS001G011082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 0 5 q11EdgeS001G011082P06LogH1 q11EdgeS001G011082P06LogH0 q11EdgeS001G011082P06LogH1_exact hBridge32
theorem q11EdgeS001G011082P06LogP0_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P06LogP0 := by
  have hBridge1 : q11EdgeS001G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P06LogP1_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P06LogP1 := by
  have hBridge1 : q11EdgeS001G011082P06LogP1 = N3.frac (189988633758201329601) (4775272192897424522524609) := rfl
  have hBridge2 : q11EdgeS001G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt4 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge8 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge10 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (189988633758201329601 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 1 * 4775272192897424522524609 := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogP0 * (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189988633758201329601 : Int) * 4775272192897424522524609 = (189988633758201329601 : Int) * 4775272192897424522524609 := rfl
  have hBridge19 : (q11EdgeS001G011082P06LogP0 * (q11EdgeS001G011082P06LogY ^ 2)) = q11EdgeS001G011082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 0 q11EdgeS001G011082P06LogP0 q11EdgeS001G011082P06LogP1 q11EdgeS001G011082P06LogP0_exact hBridge19
theorem q11EdgeS001G011082P06LogP2_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P06LogP2 := by
  have hBridge1 : q11EdgeS001G011082P06LogP2 = N3.frac (36095680957307957874222107074724238819201) (22803224516259377598466656760374378446399010602881) := rfl
  have hBridge2 : q11EdgeS001G011082P06LogP1 = N3.frac (189988633758201329601) (4775272192897424522524609) := rfl
  have hBridge3 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt4 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge8 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge10 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge9.trans hBridge8
  have hInt11 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22803224516259377598466656760374378446399010602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189988633758201329601 : Int) * (189988633758201329601 : Int) * (22803224516259377598466656760374378446399010602881 : Int) = (36095680957307957874222107074724238819201 : Int) * 4775272192897424522524609 * 4775272192897424522524609 := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogP1 * (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (36095680957307957874222107074724238819201) (22803224516259377598466656760374378446399010602881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22803224516259377598466656760374378446399010602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22803224516259377598466656760374378446399010602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36095680957307957874222107074724238819201 : Int) * 22803224516259377598466656760374378446399010602881 = (36095680957307957874222107074724238819201 : Int) * 22803224516259377598466656760374378446399010602881 := rfl
  have hBridge19 : (q11EdgeS001G011082P06LogP1 * (q11EdgeS001G011082P06LogY ^ 2)) = q11EdgeS001G011082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 1 q11EdgeS001G011082P06LogP1 q11EdgeS001G011082P06LogP2 q11EdgeS001G011082P06LogP1_exact hBridge19
theorem q11EdgeS001G011082P06LogP3_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P06LogP3 := by
  have hBridge1 : q11EdgeS001G011082P06LogP3 = N3.frac (6857769109650863571229434239359786092869238675373856448468801) (108891603940890230578711097846596340103044397322960771399102351801248798529) := rfl
  have hBridge2 : q11EdgeS001G011082P06LogP2 = N3.frac (36095680957307957874222107074724238819201) (22803224516259377598466656760374378446399010602881) := rfl
  have hBridge3 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt4 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge8 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge10 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge9.trans hBridge8
  have hInt11 : (22803224516259377598466656760374378446399010602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108891603940890230578711097846596340103044397322960771399102351801248798529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36095680957307957874222107074724238819201 : Int) * (189988633758201329601 : Int) * (108891603940890230578711097846596340103044397322960771399102351801248798529 : Int) = (6857769109650863571229434239359786092869238675373856448468801 : Int) * 22803224516259377598466656760374378446399010602881 * 4775272192897424522524609 := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogP2 * (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (6857769109650863571229434239359786092869238675373856448468801) (108891603940890230578711097846596340103044397322960771399102351801248798529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108891603940890230578711097846596340103044397322960771399102351801248798529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108891603940890230578711097846596340103044397322960771399102351801248798529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6857769109650863571229434239359786092869238675373856448468801 : Int) * 108891603940890230578711097846596340103044397322960771399102351801248798529 = (6857769109650863571229434239359786092869238675373856448468801 : Int) * 108891603940890230578711097846596340103044397322960771399102351801248798529 := rfl
  have hBridge19 : (q11EdgeS001G011082P06LogP2 * (q11EdgeS001G011082P06LogY ^ 2)) = q11EdgeS001G011082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 2 q11EdgeS001G011082P06LogP2 q11EdgeS001G011082P06LogP3 q11EdgeS001G011082P06LogP2_exact hBridge19
theorem q11EdgeS001G011082P06LogP4_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P06LogP4 := by
  have hBridge1 : q11EdgeS001G011082P06LogP4 = N3.frac (1302898183771764334201329061103372765466221606309415379283892420122985658766278401) (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161) := rfl
  have hBridge2 : q11EdgeS001G011082P06LogP3 = N3.frac (6857769109650863571229434239359786092869238675373856448468801) (108891603940890230578711097846596340103044397322960771399102351801248798529) := rfl
  have hBridge3 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt4 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge8 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge10 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge9.trans hBridge8
  have hInt11 : (108891603940890230578711097846596340103044397322960771399102351801248798529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6857769109650863571229434239359786092869238675373856448468801 : Int) * (189988633758201329601 : Int) * (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 : Int) = (1302898183771764334201329061103372765466221606309415379283892420122985658766278401 : Int) * 108891603940890230578711097846596340103044397322960771399102351801248798529 * 4775272192897424522524609 := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogP3 * (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (1302898183771764334201329061103372765466221606309415379283892420122985658766278401) (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1302898183771764334201329061103372765466221606309415379283892420122985658766278401 : Int) * 519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 = (1302898183771764334201329061103372765466221606309415379283892420122985658766278401 : Int) * 519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 := rfl
  have hBridge19 : (q11EdgeS001G011082P06LogP3 * (q11EdgeS001G011082P06LogY ^ 2)) = q11EdgeS001G011082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 3 q11EdgeS001G011082P06LogP3 q11EdgeS001G011082P06LogP4 q11EdgeS001G011082P06LogP3_exact hBridge19
theorem q11EdgeS001G011082P06LogP5_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P06LogP5 := by
  have hBridge1 : q11EdgeS001G011082P06LogP5 = N3.frac (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001) (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049) := rfl
  have hBridge2 : q11EdgeS001G011082P06LogP4 = N3.frac (1302898183771764334201329061103372765466221606309415379283892420122985658766278401) (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161) := rfl
  have hBridge3 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt4 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge8 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge10 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge9.trans hBridge8
  have hInt11 : (519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1302898183771764334201329061103372765466221606309415379283892420122985658766278401 : Int) * (189988633758201329601 : Int) * (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 : Int) = (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001 : Int) * 519987048338932725480579419632038658077786325251862923166456562451096325106167433267063459085500161 * 4775272192897424522524609 := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogP4 * (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001) (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001 : Int) * 2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 = (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001 : Int) * 2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 := rfl
  have hBridge19 : (q11EdgeS001G011082P06LogP4 * (q11EdgeS001G011082P06LogY ^ 2)) = q11EdgeS001G011082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 4 q11EdgeS001G011082P06LogP4 q11EdgeS001G011082P06LogP5 q11EdgeS001G011082P06LogP4_exact hBridge19
theorem q11EdgeS001G011082P06LogP6_exact : (q11EdgeS001G011082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P06LogP6 := by
  have hBridge1 : q11EdgeS001G011082P06LogP6 = N3.frac (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601) (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841) := rfl
  have hBridge2 : q11EdgeS001G011082P06LogP5 = N3.frac (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001) (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049) := rfl
  have hBridge3 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hInt4 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge8 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge10 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge9.trans hBridge8
  have hInt11 : (2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247535845860839425123545414415281475950255253539811561496835950996272681367503114321862997940728248001 : Int) * (189988633758201329601 : Int) * (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 : Int) = (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601 : Int) * 2483079692599714363520728219212978440315810209257811413325431629584866204443742670481489945739601383347095345323733195962049 * 4775272192897424522524609 := rfl
  have hBridge15 : (q11EdgeS001G011082P06LogP5 * (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601) (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601 : Int) * 11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 = (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601 : Int) * 11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 := rfl
  have hBridge19 : (q11EdgeS001G011082P06LogP5 * (q11EdgeS001G011082P06LogY ^ 2)) = q11EdgeS001G011082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06LogY ^ 2) 5 q11EdgeS001G011082P06LogP5 q11EdgeS001G011082P06LogP6 q11EdgeS001G011082P06LogP5_exact hBridge19
def q11EdgeS001G011082P06LogPositive : QI := ⟨((748252622595 : Rat) / 1099511627776), ((748252622597 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P06LogPositive_exact : logPos q11EdgeS001G011082P06LogArgument q11EdgeS001G011082P06LogK = q11EdgeS001G011082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P06LogArgument q11EdgeS001G011082P06LogK q11EdgeS001G011082P06LogDown q11EdgeS001G011082P06LogUp q11EdgeS001G011082P06LogY q11EdgeS001G011082P06LogH0 q11EdgeS001G011082P06LogP6 q11EdgeS001G011082P06LogPositive
    q11EdgeS001G011082P06LogDown_exact q11EdgeS001G011082P06LogUp_exact q11EdgeS001G011082P06LogY_exact q11EdgeS001G011082P06LogH0_exact q11EdgeS001G011082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06LogDown = N3.frac (1085727991327) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P06LogUp = N3.frac (33928999729) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G011082P06LogY = N3.frac (-13783636449) (2185239619103) := rfl
  have hBridge7 : q11EdgeS001G011082P06LogH0 = N3.frac (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188) (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715) := rfl
  have hBridge8 : q11EdgeS001G011082P06LogP6 = N3.frac (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601) (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085727991327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085727991326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185239619103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185239619102 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13783636449 : Int) * 1 < (0 : Int) * 2185239619103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13783636448 rfl
  have hBridge16 : q11EdgeS001G011082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082P06LogY) = N3.frac (13783636449) (2185239619103) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13783636449) (2185239619103))
  have hInt18 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13783636449 : Int) * (86908941837508069332698458940847607805905314951092378242241187278545412749502486719414529273866419755536400030293960152609188 : Int) * (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) = (-1197921258455497259785801586183197021907933416602701557105850180421593666875791782561860541639442686499545193003804533344057606169093412 : Int) * 2185239619103 * 86907789240990002723225487672454245411053357324023399466390107035470317155530993466852148100886048417148337086330661858671715 := rfl
  have hBridge22 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0) = N3.frac (-1197921258455497259785801586183197021907933416602701557105850180421593666875791782561860541639442686499545193003804533344057606169093412) (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1197921258455497259785801586183197021907933416602701557105850180421593666875791782561860541639442686499545193003804533344057606169093412 : Int) * (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) = (-2395842516910994519571603172366394043815866833205403114211700360843187333751583565123721083278885372999090386007609066688115212338186824 : Int) * 1 * 189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) = N3.frac (-2395842516910994519571603172366394043815866833205403114211700360843187333751583565123721083278885372999090386007609066688115212338186824) (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25911219633368156489599195710123993750253753613814846245896781668620226577218621034850761911643146649669201748391303630652006826357615800392296086272601370654623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13783636449 : Int) * (47028997161281598067324893944810438826784338659246447815599783868929830628207714921247753184385605364219055257577470377601 : Int) * (25911219633368156489599195710123993750253753613814846245896781668620226577218621034850761911643146649669201748391303630652006826357615800392296086272601370654623 : Int) = (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * 2185239619103 * 11857381408819700794785364235271583383286984293568350713514700167592107188477912176475845305212789382083907953362372710786771817698120502166032563841 := rfl
  have hBridge32 : ((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) = N3.frac (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849) (25911219633368156489599195710123993750253753613814846245896781668620226577218621034850761911643146649669201748391303630652006826357615800392296086272601370654623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185239619103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13783636449 : Int) * (-13783636449 : Int) * (4775272192897424522524609 : Int) = (189988633758201329601 : Int) * 2185239619103 * 2185239619103 := rfl
  have hBridge37 : (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) = N3.frac (189988633758201329601) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082P06LogY ^ 2) = (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogY) := pow_two q11EdgeS001G011082P06LogY
  have hBridge39 : (q11EdgeS001G011082P06LogY ^ 2) = N3.frac (189988633758201329601) (4775272192897424522524609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4775272192897424522524609 - (189988633758201329601 : Int) * 1) * (4775272192897424522524609 : Int) = (4775082204263666321195008 : Int) * 1 * 4775272192897424522524609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2)) = N3.frac (4775082204263666321195008) (4775272192897424522524609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25911219633368156489599195710123993750253753613814846245896781668620226577218621034850761911643146649669201748391303630652006826357615800392296086272601370654623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4775272192897424522524609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25910188731459680077086078772131435528423298736158415013703085137064684395140402572744440626824023915762132619174378601592298452643172323768111088589961613541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4775082204263666321195008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * 4775272192897424522524609 * (25910188731459680077086078772131435528423298736158415013703085137064684395140402572744440626824023915762132619174378601592298452643172323768111088589961613541376 : Int) = (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * 25911219633368156489599195710123993750253753613814846245896781668620226577218621034850761911643146649669201748391303630652006826357615800392296086272601370654623 * (4775082204263666321195008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))) = N3.frac (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849) (25910188731459680077086078772131435528423298736158415013703085137064684395140402572744440626824023915762132619174378601592298452643172323768111088589961613541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25910188731459680077086078772131435528423298736158415013703085137064684395140402572744440626824023915762132619174378601592298452643172323768111088589961613541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * (12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 : Int) = (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * 1 * 25910188731459680077086078772131435528423298736158415013703085137064684395140402572744440626824023915762132619174378601592298452643172323768111088589961613541376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2)))) = N3.frac (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849) (12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G011082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G011082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G011082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((33928999729 : Int) * 1099511627776 - (1085727991327 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082P06LogUp - q11EdgeS001G011082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085727991327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085727991327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085727991327 : Int) = (1 : Int) * 1099511627776 * (1085727991327 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082P06LogUp - q11EdgeS001G011082P06LogDown) / q11EdgeS001G011082P06LogDown) = N3.frac (1) (1085727991327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2395842516910994519571603172366394043815866833205403114211700360843187333751583565123721083278885372999090386007609066688115212338186824 : Int) * 12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 - (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * 189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645) * (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) = (-817167497622854426067457337461231503595016914874381453824607346292642994160423228125283990457593815301072387136119651056435592228200449075430920334051801049573 : Int) * 189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 * 12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) = N3.frac (-817167497622854426067457337461231503595016914874381453824607346292642994160423228125283990457593815301072387136119651056435592228200449075430920334051801049573) (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-817167497622854426067457337461231503595016914874381453824607346292642994160423228125283990457593815301072387136119651056435592228200449075430920334051801049573 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440) * (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 : Int) = (4203965012535620070695274464130418137131878066747519428123989253596190111746450666163631557161997715233853893860035392842020272832870862196262420457369617264928851522030439723 : Int) * 64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogK : Rat) * L2.lo)) = N3.frac (4203965012535620070695274464130418137131878066747519428123989253596190111746450666163631557161997715233853893860035392842020272832870862196262420457369617264928851522030439723) (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2395842516910994519571603172366394043815866833205403114211700360843187333751583565123721083278885372999090386007609066688115212338186824 : Int) * 12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 + (648230599432158566673747364102748559008549407805949128984877611732303452070360426931511695351653247769179690468689904137918936778849 : Int) * 189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645) * (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) = (-817167497622854426067457330978925509273431248136907812797121756207148916100931938276507873134559294597468117821002697539903114536403544388531878954862433261083 : Int) * 189914344258064795025532197412935337267245524224758248801393530948598556371415154573215169572397573259896048187983064347953668504119771645 * 12955094365729840038543039386065717764211649368079207506851542568532342197570201286372220313412011957881066309587189300796149226321586161884055544294980806770688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) = N3.frac (-817167497622854426067457330978925509273431248136907812797121756207148916100931938276507873134559294597468117821002697539903114536403544388531878954862433261083) (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085727991327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-817167497622854426067457330978925509273431248136907812797121756207148916100931938276507873134559294597468117821002697539903114536403544388531878954862433261083 : Int) * 1085727991327 + (1 : Int) * 64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440) * (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) = (-817167497563193560412258341894867596742518474217781903691917646887233658343660557675965480951282019835627340205568264784554830443963804356647469502445473486363 : Int) * 64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 * 1085727991327 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogUp - q11EdgeS001G011082P06LogDown) / q11EdgeS001G011082P06LogDown)) = N3.frac (-817167497563193560412258341894867596742518474217781903691917646887233658343660557675965480951282019835627340205568264784554830443963804356647469502445473486363) (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-817167497563193560412258341894867596742518474217781903691917646887233658343660557675965480951282019835627340205568264784554830443963804356647469502445473486363 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440) * (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 : Int) = (4203965012541309774228444636573332442537038363911189790496745062068423442792652408649820466739764400900634952028218857470362528742997795410713656892612676268055976091110306517 : Int) * 64775471828649200192715196930328588821058246840396037534257712842661710987851006431861101567060059789405331547935946503980746131607930809420277721474904033853440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogUp - q11EdgeS001G011082P06LogDown) / q11EdgeS001G011082P06LogDown)) + ((q11EdgeS001G011082P06LogK : Rat) * L2.hi)) = N3.frac (4203965012541309774228444636573332442537038363911189790496745062068423442792652408649820466739764400900634952028218857470362528742997795410713656892612676268055976091110306517) (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748252622595 : Int) * 6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 ≤ (4203965012535620070695274464130418137131878066747519428123989253596190111746450666163631557161997715233853893860035392842020272832870862196262420457369617264928851522030439723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5320501805107823716490982830338084254527338030766325074620589448019684366782597587415989879516340267262884002417376247465456138049941471119619271567642893813903904456780546048 rfl
  have hInt115 : (4203965012535620070695274464130418137131878066747519428123989253596190111746450666163631557161997715233853893860035392842020272832870862196262420457369617264928851522030439723 : Int) * 1099511627776 < ((748252622595 : Int)+1) * 6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856968576500109346321364289024612280684057885256551429729854663104517502023383708347130921175270048956954287600318846069084623097360279961873888820817650186096095543219453951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogK : Rat) * L2.lo))) = N3.frac (748252622595) 1099511627776 := root129_rdn_cert (748252622595 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748252622597 : Int)-1) * 6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 < (4203965012541309774228444636573332442537038363911189790496745062068423442792652408649820466739764400900634952028218857470362528742997795410713656892612676268055976091110306517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5398926616818685365997962084279581243951018137899969218534306853587437441053761460141594495051699147746187678915593814118536078302758779528061529913098959021230801676971016191 rfl
  have hInt119 : (4203965012541309774228444636573332442537038363911189790496745062068423442792652408649820466739764400900634952028218857470362528742997795410713656892612676268055976091110306517 : Int) * 1099511627776 ≤ (748252622597 : Int) * 6177470381607933062812347119362696535211395916022876504350444111124201868805981295763120800691610316219838290017695093534540761147301751081493160388460544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778543764789247696814385035083115291260377778122907285816137257536764427752219835621526305639911168473650611102101279416004682844542971553431630475361584978769198323028983808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogUp - q11EdgeS001G011082P06LogDown) / q11EdgeS001G011082P06LogDown)) + ((q11EdgeS001G011082P06LogK : Rat) * L2.hi))) = N3.frac (748252622597) 1099511627776 := root129_rup_cert (748252622597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082P06LogPositive.lo = N3.frac (748252622595) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G011082P06LogPositive.hi = N3.frac (748252622597) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748252622595 : Int) * 1099511627776 = (748252622595 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogK : Rat) * L2.lo))) = q11EdgeS001G011082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748252622597 : Int) * 1099511627776 = (748252622597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082P06LogY * q11EdgeS001G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P06LogY) * q11EdgeS001G011082P06LogP6) / ((1 : Rat) - (q11EdgeS001G011082P06LogY ^ 2))))) + ((q11EdgeS001G011082P06LogUp - q11EdgeS001G011082P06LogDown) / q11EdgeS001G011082P06LogDown)) + ((q11EdgeS001G011082P06LogK : Rat) * L2.hi))) = q11EdgeS001G011082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082P06LogValue : QI := ⟨((748252622595 : Rat) / 1099511627776), ((748252622597 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P06LogValue_exact : logI q11EdgeS001G011082P06LogArgument = q11EdgeS001G011082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P06LogArgument q11EdgeS001G011082P06LogK q11EdgeS001G011082P06LogPositive q11EdgeS001G011082P06LogValue q11EdgeS001G011082P06LogK_exact q11EdgeS001G011082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06LogArgument = N3.frac (49527542712969644142730816386250681179021841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (49527542712969644142730816386250681179021841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49527542712969644142730816386250681179021840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P06LogPositive.lo = N3.frac (748252622595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G011082P06LogPositive.hi = N3.frac (748252622597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082P06LogValue.lo = N3.frac (748252622595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G011082P06LogValue.hi = N3.frac (748252622597) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748252622595 : Int) * 1099511627776 = (748252622595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G011082P06LogPositive.lo = q11EdgeS001G011082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748252622597 : Int) * 1099511627776 = (748252622597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082P06LogPositive.hi = q11EdgeS001G011082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P06AtanMagnitude : Rat := ((7023017658360168599529 : Rat) / 452510423450000000000)
def q11EdgeS001G011082P06AtanReduced : Rat := ((452510423450000000000 : Rat) / 7023017658360168599529)
def q11EdgeS001G011082P06AtanRatio : Rat := ((452510423450000000000 : Rat) / 7023017658360168599529)
def q11EdgeS001G011082P06AtanDown : Rat := ((35422128811 : Rat) / 549755813888)
def q11EdgeS001G011082P06AtanUp : Rat := ((70844257623 : Rat) / 1099511627776)
def q11EdgeS001G011082P06AtanIndex : Nat := 0
theorem q11EdgeS001G011082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P06AtanArgument = q11EdgeS001G011082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P06AtanArgument = N3.frac (7023017658360168599529) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (7023017658360168599529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023017658360168599529 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P06AtanMagnitude = N3.frac (7023017658360168599529) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7023017658360168599529 : Int) * 452510423450000000000 = (7023017658360168599529 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P06AtanArgument = q11EdgeS001G011082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P06AtanMagnitude = q11EdgeS001G011082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P06AtanMagnitude = N3.frac (7023017658360168599529) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (7023017658360168599529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6570507234910168599528 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (7023017658360168599529 : Int) = (452510423450000000000 : Int) * 1 * (7023017658360168599529 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P06AtanMagnitude) = N3.frac (452510423450000000000) (7023017658360168599529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P06AtanReduced = N3.frac (452510423450000000000) (7023017658360168599529) := rfl
  have hInt14 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 7023017658360168599529 = (452510423450000000000 : Int) * 7023017658360168599529 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P06AtanMagnitude) = q11EdgeS001G011082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P06AtanIndex_exact : atIdx q11EdgeS001G011082P06AtanReduced = q11EdgeS001G011082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P06AtanReduced = N3.frac (452510423450000000000) (7023017658360168599529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7023017658360168599529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7023017658360168599528 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (452510423450000000000 : Int) * 8 < (1 : Int) * 7023017658360168599529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402934270760168599528 rfl
  have hBridge13 : q11EdgeS001G011082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P06AtanIndex]
theorem q11EdgeS001G011082P06AtanRatio_exact : (q11EdgeS001G011082P06AtanReduced - (q11EdgeS001G011082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P06AtanReduced * ((q11EdgeS001G011082P06AtanIndex : Rat) / 4)) = q11EdgeS001G011082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P06AtanReduced = N3.frac (452510423450000000000) (7023017658360168599529) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 1 - (0 : Int) * 7023017658360168599529) * (7023017658360168599529 : Int) = (452510423450000000000 : Int) * 7023017658360168599529 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P06AtanReduced - ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (452510423450000000000) (7023017658360168599529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7023017658360168599529 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P06AtanReduced * ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P06AtanReduced * ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (452510423450000000000 : Int) * 1 * (7023017658360168599529 : Int) = (452510423450000000000 : Int) * 7023017658360168599529 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P06AtanReduced - ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P06AtanReduced * ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (452510423450000000000) (7023017658360168599529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P06AtanRatio = N3.frac (452510423450000000000) (7023017658360168599529) := rfl
  have hInt35 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7023017658360168599529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (452510423450000000000 : Int) * 7023017658360168599529 = (452510423450000000000 : Int) * 7023017658360168599529 := rfl
  have hBridge38 : ((q11EdgeS001G011082P06AtanReduced - ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P06AtanReduced * ((q11EdgeS001G011082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P06AtanDown_exact : rdn q11EdgeS001G011082P06AtanRatio = q11EdgeS001G011082P06AtanDown := by
  have hBridge1 : q11EdgeS001G011082P06AtanRatio = N3.frac (452510423450000000000) (7023017658360168599529) := rfl
  have hInt2 : 0 < (7023017658360168599529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70844257622 : Int) * 7023017658360168599529 ≤ (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393575418812576139962 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 < ((70844257622 : Int)+1) * 7023017658360168599529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6629442239547592459566 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P06AtanRatio) = N3.frac (70844257622) 1099511627776 := root129_rdn_cert (70844257622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70844257622 : Int) * 549755813888 = (35422128811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P06AtanRatio) = q11EdgeS001G011082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P06AtanUp_exact : rup q11EdgeS001G011082P06AtanRatio = q11EdgeS001G011082P06AtanUp := by
  have hBridge1 : q11EdgeS001G011082P06AtanRatio = N3.frac (452510423450000000000) (7023017658360168599529) := rfl
  have hInt2 : 0 < (7023017658360168599529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70844257623 : Int)-1) * 7023017658360168599529 < (452510423450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393575418812576139961 rfl
  have hInt4 : (452510423450000000000 : Int) * 1099511627776 ≤ (70844257623 : Int) * 7023017658360168599529 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6629442239547592459567 rfl
  have hBridge5 : (rup q11EdgeS001G011082P06AtanRatio) = N3.frac (70844257623) 1099511627776 := root129_rup_cert (70844257623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P06AtanUp = N3.frac (70844257623) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70844257623 : Int) * 1099511627776 = (70844257623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P06AtanRatio) = q11EdgeS001G011082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P06AtanH0 : Rat := ((8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G011082P06AtanH1 : Rat := ((9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G011082P06AtanH2 : Rat := ((19075090689520235411613671800805727385670594332090616409072419216189575117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G011082P06AtanH3 : Rat := ((9013940776115568953047459369699920676384379200399 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G011082P06AtanH4 : Rat := ((3313253459054702543978495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G011082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P06AtanP1 : Rat := ((1254727209503076273721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G011082P06AtanP2 : Rat := ((1574340370267376658933226486559006515185841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G011082P06AtanP3 : Rat := ((1975367699593625386057683456871156566425792283299223490099584361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G011082P06AtanP4 : Rat := ((2478547601453620636380089462028507611037544916278840398947220350789669884542766877281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G011082P06AtanP5 : Rat := ((3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G011082P06AtanP6 : Rat := ((3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G011082P06AtanH6_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 6 0 = q11EdgeS001G011082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P06AtanH5_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 5 1 = q11EdgeS001G011082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1254727209503076273721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH6)) = q11EdgeS001G011082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P06AtanDown ^ 2) 5 0 q11EdgeS001G011082P06AtanH6 q11EdgeS001G011082P06AtanH5 q11EdgeS001G011082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db5db2cdb409051d : q11EdgeS001G011082P06AtanH4 = N3.frac (3313253459054702543978495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanH4_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 4 2 = q11EdgeS001G011082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH4 = N3.frac (3313253459054702543978495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db5db2cdb409051d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1254727209503076273721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1254727209503076273721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH5) = N3.frac (-1254727209503076273721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1254727209503076273721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313253459054702543978495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH5)) = N3.frac (3313253459054702543978495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313253459054702543978495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313253459054702543978495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH5)) = q11EdgeS001G011082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P06AtanDown ^ 2) 4 1 q11EdgeS001G011082P06AtanH5 q11EdgeS001G011082P06AtanH4 q11EdgeS001G011082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e55f53248edc391e : q11EdgeS001G011082P06AtanH3 = N3.frac (9013940776115568953047459369699920676384379200399) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanH3_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 3 3 = q11EdgeS001G011082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH3 = N3.frac (9013940776115568953047459369699920676384379200399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e55f53248edc391e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P06AtanH4 = N3.frac (3313253459054702543978495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db5db2cdb409051d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1254727209503076273721 : Int) * (3313253459054702543978495 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4157229267056121905405790390297215390957629895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH4) = N3.frac (-4157229267056121905405790390297215390957629895) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4157229267056121905405790390297215390957629895 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9013940776115568953047459369699920676384379200399 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH4)) = N3.frac (9013940776115568953047459369699920676384379200399) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9013940776115568953047459369699920676384379200399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9013940776115568953047459369699920676384379200399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH4)) = q11EdgeS001G011082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P06AtanDown ^ 2) 3 2 q11EdgeS001G011082P06AtanH4 q11EdgeS001G011082P06AtanH3 q11EdgeS001G011082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7b790259474613dd : q11EdgeS001G011082P06AtanH2 = N3.frac (19075090689520235411613671800805727385670594332090616409072419216189575117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanH2_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 2 4 = q11EdgeS001G011082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH2 = N3.frac (19075090689520235411613671800805727385670594332090616409072419216189575117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b790259474613dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P06AtanH3 = N3.frac (9013940776115568953047459369699920676384379200399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e55f53248edc391e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1254727209503076273721 : Int) * (9013940776115568953047459369699920676384379200399 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11310036756641481431094289885237433704775947753139024367619586436414679 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH3) = N3.frac (-11310036756641481431094289885237433704775947753139024367619586436414679) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11310036756641481431094289885237433704775947753139024367619586436414679 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19075090689520235411613671800805727385670594332090616409072419216189575117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH3)) = N3.frac (19075090689520235411613671800805727385670594332090616409072419216189575117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19075090689520235411613671800805727385670594332090616409072419216189575117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19075090689520235411613671800805727385670594332090616409072419216189575117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH3)) = q11EdgeS001G011082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P06AtanDown ^ 2) 2 3 q11EdgeS001G011082P06AtanH3 q11EdgeS001G011082P06AtanH2 q11EdgeS001G011082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fc60cd9978c0eb8 : q11EdgeS001G011082P06AtanH1 = N3.frac (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanH1_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 1 5 = q11EdgeS001G011082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH1 = N3.frac (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fc60cd9978c0eb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P06AtanH2 = N3.frac (19075090689520235411613671800805727385670594332090616409072419216189575117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b790259474613dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1254727209503076273721 : Int) * (19075090689520235411613671800805727385670594332090616409072419216189575117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-23934035311879836072010969180968290931005332518293403909396608956793643678764705419186582600357 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH2) = N3.frac (-23934035311879836072010969180968290931005332518293403909396608956793643678764705419186582600357) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-23934035311879836072010969180968290931005332518293403909396608956793643678764705419186582600357 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH2)) = N3.frac (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH2)) = q11EdgeS001G011082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P06AtanDown ^ 2) 1 4 q11EdgeS001G011082P06AtanH2 q11EdgeS001G011082P06AtanH1 q11EdgeS001G011082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d713fc55d2dd76fb : q11EdgeS001G011082P06AtanH0 = N3.frac (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanH0_exact : hsum (-q11EdgeS001G011082P06AtanDown ^ 2) 0 6 = q11EdgeS001G011082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge8 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (-1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P06AtanH0 = N3.frac (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d713fc55d2dd76fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P06AtanH1 = N3.frac (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fc60cd9978c0eb8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1254727209503076273721 : Int) * (9613038724409413699733653369201190663624165461708011085500107520084861759745609651129724395570523 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12061741253523235525404733825787591228005599020135589423935024006903544463905579767359690847973170833365634708707126083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH1) = N3.frac (-12061741253523235525404733825787591228005599020135589423935024006903544463905579767359690847973170833365634708707126083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12061741253523235525404733825787591228005599020135589423935024006903544463905579767359690847973170833365634708707126083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH1)) = N3.frac (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P06AtanDown ^ 2)) * q11EdgeS001G011082P06AtanH1)) = q11EdgeS001G011082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P06AtanDown ^ 2) 0 5 q11EdgeS001G011082P06AtanH1 q11EdgeS001G011082P06AtanH0 q11EdgeS001G011082P06AtanH1_exact hBridge33
theorem q11EdgeS001G011082P06AtanP0_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32ecdb56e138f1a1 : q11EdgeS001G011082P06AtanP1 = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanP1_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP1 = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32ecdb56e138f1a1
  have hBridge2 : q11EdgeS001G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge10 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1254727209503076273721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06AtanP0 * (q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1254727209503076273721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1254727209503076273721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P06AtanP0 * (q11EdgeS001G011082P06AtanDown ^ 2)) = q11EdgeS001G011082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06AtanDown ^ 2) 0 q11EdgeS001G011082P06AtanP0 q11EdgeS001G011082P06AtanP1 q11EdgeS001G011082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b423563895dd3601 : q11EdgeS001G011082P06AtanP2 = N3.frac (1574340370267376658933226486559006515185841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanP2_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP2 = N3.frac (1574340370267376658933226486559006515185841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b423563895dd3601
  have hBridge2 : q11EdgeS001G011082P06AtanP1 = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32ecdb56e138f1a1
  have hBridge3 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge10 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1254727209503076273721 : Int) * (1254727209503076273721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1574340370267376658933226486559006515185841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06AtanP1 * (q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (1574340370267376658933226486559006515185841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1574340370267376658933226486559006515185841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1574340370267376658933226486559006515185841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P06AtanP1 * (q11EdgeS001G011082P06AtanDown ^ 2)) = q11EdgeS001G011082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06AtanDown ^ 2) 1 q11EdgeS001G011082P06AtanP1 q11EdgeS001G011082P06AtanP2 q11EdgeS001G011082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_768b5fa207e4fed6 : q11EdgeS001G011082P06AtanP3 = N3.frac (1975367699593625386057683456871156566425792283299223490099584361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanP3_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP3 = N3.frac (1975367699593625386057683456871156566425792283299223490099584361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_768b5fa207e4fed6
  have hBridge2 : q11EdgeS001G011082P06AtanP2 = N3.frac (1574340370267376658933226486559006515185841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b423563895dd3601
  have hBridge3 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge10 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1574340370267376658933226486559006515185841 : Int) * (1254727209503076273721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1975367699593625386057683456871156566425792283299223490099584361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06AtanP2 * (q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (1975367699593625386057683456871156566425792283299223490099584361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1975367699593625386057683456871156566425792283299223490099584361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1975367699593625386057683456871156566425792283299223490099584361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P06AtanP2 * (q11EdgeS001G011082P06AtanDown ^ 2)) = q11EdgeS001G011082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06AtanDown ^ 2) 2 q11EdgeS001G011082P06AtanP2 q11EdgeS001G011082P06AtanP3 q11EdgeS001G011082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cec29540f00ba3fc : q11EdgeS001G011082P06AtanP4 = N3.frac (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanP4_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP4 = N3.frac (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cec29540f00ba3fc
  have hBridge2 : q11EdgeS001G011082P06AtanP3 = N3.frac (1975367699593625386057683456871156566425792283299223490099584361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_768b5fa207e4fed6
  have hBridge3 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge10 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1975367699593625386057683456871156566425792283299223490099584361 : Int) * (1254727209503076273721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06AtanP3 * (q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P06AtanP3 * (q11EdgeS001G011082P06AtanDown ^ 2)) = q11EdgeS001G011082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06AtanDown ^ 2) 3 q11EdgeS001G011082P06AtanP3 q11EdgeS001G011082P06AtanP4 q11EdgeS001G011082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e5b263026087b4b : q11EdgeS001G011082P06AtanP5 = N3.frac (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanP5_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP5 = N3.frac (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e5b263026087b4b
  have hBridge2 : q11EdgeS001G011082P06AtanP4 = N3.frac (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cec29540f00ba3fc
  have hBridge3 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge10 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2478547601453620636380089462028507611037544916278840398947220350789669884542766877281 : Int) * (1254727209503076273721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06AtanP4 * (q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P06AtanP4 * (q11EdgeS001G011082P06AtanDown ^ 2)) = q11EdgeS001G011082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06AtanDown ^ 2) 4 q11EdgeS001G011082P06AtanP4 q11EdgeS001G011082P06AtanP5 q11EdgeS001G011082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_259aa80641bbd810 : q11EdgeS001G011082P06AtanP6 = N3.frac (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanP6_exact : (q11EdgeS001G011082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P06AtanP6 = N3.frac (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_259aa80641bbd810
  have hBridge2 : q11EdgeS001G011082P06AtanP5 = N3.frac (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e5b263026087b4b
  have hBridge3 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35422128811 : Int) * (35422128811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1254727209503076273721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P06AtanDown ^ 2) = (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanDown) := pow_two q11EdgeS001G011082P06AtanDown
  have hBridge10 : (q11EdgeS001G011082P06AtanDown ^ 2) = N3.frac (1254727209503076273721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3109901115592444255609403186615384930026317457850143826637218270355568105689663730403902095214708772232601 : Int) * (1254727209503076273721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P06AtanP5 * (q11EdgeS001G011082P06AtanDown ^ 2)) = N3.frac (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P06AtanP5 * (q11EdgeS001G011082P06AtanDown ^ 2)) = q11EdgeS001G011082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P06AtanDown ^ 2) 5 q11EdgeS001G011082P06AtanP5 q11EdgeS001G011082P06AtanP6 q11EdgeS001G011082P06AtanP5_exact hBridge19
def q11EdgeS001G011082P06AtanSeries : QI := ⟨((1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Rat) / (45045 * 2 ^ 507)), ((1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G011082P06AtanShifted : QI := ⟨((1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Rat) / (45045 * 2 ^ 507)), ((1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G011082P06AtanPositive : QI := ⟨((542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721 : Rat) / (859165191650390625 * 2 ^ 507)), ((542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G011082P06AtanValue : QI := ⟨((1656362362759 : Rat) / 1099511627776), ((1656362362761 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_629977a4c34552f8 : q11EdgeS001G011082P06AtanSeries.lo = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a145d140a562951 : q11EdgeS001G011082P06AtanSeries.hi = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanSeries_exact : atser q11EdgeS001G011082P06AtanRatio = q11EdgeS001G011082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P06AtanRatio q11EdgeS001G011082P06AtanDown q11EdgeS001G011082P06AtanUp q11EdgeS001G011082P06AtanH0 q11EdgeS001G011082P06AtanP6 q11EdgeS001G011082P06AtanSeries
    q11EdgeS001G011082P06AtanDown_exact q11EdgeS001G011082P06AtanUp_exact q11EdgeS001G011082P06AtanH0_exact q11EdgeS001G011082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06AtanDown = N3.frac (35422128811) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G011082P06AtanUp = N3.frac (70844257623) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082P06AtanH0 = N3.frac (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d713fc55d2dd76fb
  have hBridge7 : q11EdgeS001G011082P06AtanP6 = N3.frac (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_259aa80641bbd810
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35422128811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35422128811 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35422128811 : Int) * (8725727152858916474589595198782060206186477381598281863660278521318627715583315845419867993835305721671912188421732390077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (309083831178208826272802649491605286939494620897312341230859525726285040515146885878959928456250353192627787818955507513078392208447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanH0) = N3.frac (309083831178208826272802649491605286939494620897312341230859525726285040515146885878959928456250353192627787818955507513078392208447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35422128811 : Int) * (3902077548597811427201896801912018296883752633043984217004156571815612996404828752932607246955123193869948386105596824955778321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) = N3.frac (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) / (13 : Rat)) = N3.frac (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((309083831178208826272802649491605286939494620897312341230859525726285040515146885878959928456250353192627787818955507513078392208447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanH0) - ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) / (13 : Rat))) = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((309083831178208826272802649491605286939494620897312341230859525726285040515146885878959928456250353192627787818955507513078392208447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (138219893556942788807033337820856463201205125660744423963372210609264815699577523988775307903716461309635037314554013381616199065223306331 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214393127794424264994558265395703204047399371886747833765428478852288112326152474765195761375536438077391661630823643462532646496153289267796762917909810099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanH0) + ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) / (13 : Rat))) = N3.frac (1214393127794424264994558265395703204047399371886747833765428478852288112326152474765195761375536438077391661630823643462532646496153289267796762917909810099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((70844257623 : Int) * 549755813888 - (35422128811 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G011082P06AtanUp - q11EdgeS001G011082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1214393127794424264994558265395703204047399371886747833765428478852288112326152474765195761375536438077391661630823643462532646496153289267796762917909810099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanH0) + ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P06AtanUp - q11EdgeS001G011082P06AtanDown)) = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P06AtanSeries.lo = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_629977a4c34552f8
  have hBridge52 : q11EdgeS001G011082P06AtanSeries.hi = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a145d140a562951
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanH0) - ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) / (13 : Rat))) = q11EdgeS001G011082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanH0) + ((q11EdgeS001G011082P06AtanDown * q11EdgeS001G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P06AtanUp - q11EdgeS001G011082P06AtanDown)) = q11EdgeS001G011082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce401e48d9fbe40e : q11EdgeS001G011082P06AtanShifted.lo = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29b27170a13c74ae : q11EdgeS001G011082P06AtanShifted.hi = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanShifted_exact : atanS q11EdgeS001G011082P06AtanReduced = q11EdgeS001G011082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P06AtanReduced q11EdgeS001G011082P06AtanRatio q11EdgeS001G011082P06AtanIndex q11EdgeS001G011082P06AtanSeries q11EdgeS001G011082P06AtanShifted
    q11EdgeS001G011082P06AtanIndex_exact q11EdgeS001G011082P06AtanRatio_exact q11EdgeS001G011082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06AtanSeries.lo = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_629977a4c34552f8
  have hBridge5 : q11EdgeS001G011082P06AtanSeries.hi = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a145d140a562951
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P06AtanSeries.lo) = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P06AtanSeries.hi) = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P06AtanShifted.lo = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce401e48d9fbe40e
  have hBridge17 : q11EdgeS001G011082P06AtanShifted.hi = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29b27170a13c74ae
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P06AtanSeries.lo) = q11EdgeS001G011082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P06AtanSeries.hi) = q11EdgeS001G011082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d1ab2d5275048fd8 : q11EdgeS001G011082P06AtanPositive.lo = N3.frac (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a019446a97c4f92b : q11EdgeS001G011082P06AtanPositive.hi = N3.frac (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P06AtanPositive_exact : atanP q11EdgeS001G011082P06AtanMagnitude = q11EdgeS001G011082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P06AtanMagnitude q11EdgeS001G011082P06AtanReduced q11EdgeS001G011082P06AtanShifted q11EdgeS001G011082P06AtanPositive
    q11EdgeS001G011082P06AtanReduced_exact q11EdgeS001G011082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06AtanMagnitude = N3.frac (7023017658360168599529) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (7023017658360168599529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6570507234910168599528 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P06AtanShifted.lo = N3.frac (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce401e48d9fbe40e
  have hBridge24 : q11EdgeS001G011082P06AtanShifted.hi = N3.frac (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29b27170a13c74ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1214393127811589690220264304221702233248575296721030744328946987823290398122822991119582521917323448381651304677807823652030175955177392547151443192765991859 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P06AtanShifted.hi) = N3.frac (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1214393127794423307130695915782176771306368273351457849413907649893430046156732952560022963303295195864507888875746767691724056636840554667537240920396936269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P06AtanShifted.lo) = N3.frac (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P06AtanPositive.lo = N3.frac (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ab2d5275048fd8
  have hBridge46 : q11EdgeS001G011082P06AtanPositive.hi = N3.frac (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a019446a97c4f92b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P06AtanShifted.hi) = q11EdgeS001G011082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P06AtanShifted.lo) = q11EdgeS001G011082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P06AtanValue_exact : atanI q11EdgeS001G011082P06AtanArgument = q11EdgeS001G011082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P06AtanArgument q11EdgeS001G011082P06AtanMagnitude q11EdgeS001G011082P06AtanPositive q11EdgeS001G011082P06AtanValue
    q11EdgeS001G011082P06AtanMagnitude_exact q11EdgeS001G011082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06AtanArgument = N3.frac (7023017658360168599529) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (7023017658360168599529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023017658360168599529 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P06AtanPositive.lo = N3.frac (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1ab2d5275048fd8
  have hBridge10 : q11EdgeS001G011082P06AtanPositive.hi = N3.frac (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a019446a97c4f92b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1656362362759 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93345207314925289912749876969921601430357690376896575013051381558583413275880355326339779314472129736807766046905471286561886241179587661834450206157905742201263275114496 rfl
  have hInt13 : (542300496761662414172079764164848476250097250082241730685566222959855261978790190204991018126269004087854290630329973930226578137078851500967815111920569165127958245413721 : Int) * 1099511627776 < ((1656362362759 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266639851114473417447465283903123329750303054164143106242502475072008253860468681110957343021515059615881908480745757713951276163872676815917462697317294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P06AtanPositive.lo) = N3.frac (1656362362759) 1099511627776 := root129_rdn_cert (1656362362759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1656362362761 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93365297155110619923544945239812322550738990824673633748035723255399393313787666809651903161116901432366978557228028711363319767019982099577945800918847210190240871350271 rfl
  have hInt17 : (542300496761989836947041928311203947988615836555734856321752106828012203548483678302222489771697076718258996300490383509045425819225180267880747025637439976766900915399847 : Int) * 1099511627776 ≤ (1656362362761 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266619761274288087436670215633232608629921753716366047507518133375192273822561369627645219174870287920322695970423200289149842638032282378173967102556352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G011082P06AtanPositive.hi) = N3.frac (1656362362761) 1099511627776 := root129_rup_cert (1656362362761 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P06AtanValue.lo = N3.frac (1656362362759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G011082P06AtanValue.hi = N3.frac (1656362362761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656362362759 : Int) * 1099511627776 = (1656362362759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P06AtanPositive.lo) = q11EdgeS001G011082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656362362761 : Int) * 1099511627776 = (1656362362761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P06AtanPositive.hi) = q11EdgeS001G011082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P06 : EV := ⟨⟨((-13556553401 : Rat) / 17179869184), ((-867619417661 : Rat) / 1099511627776)⟩, ⟨((748252622595 : Rat) / 2199023255552), ((748252622597 : Rat) / 2199023255552)⟩, ⟨((1656362362759 : Rat) / 1099511627776), ((1656362362761 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G011082P06AtU_exact : edge q11EdgeS001G011082P06U q11EdgeS001G011082Y = q11EdgeS001G011082P06 := by
  refine q11Edge082_exact q11EdgeS001G011082P06U q11EdgeS001G011082Y q11EdgeS001G011082P06LogArgument q11EdgeS001G011082P06AtanArgument q11EdgeS001G011082P06LogValue q11EdgeS001G011082P06AtanValue q11EdgeS001G011082P06
    q11EdgeS001G011082P06LogArgument_exact q11EdgeS001G011082P06AtanArgument_exact q11EdgeS001G011082P06LogValue_exact q11EdgeS001G011082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P06U = N3.frac (7023017658360168599529) (5007809373708773605000) := rfl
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
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (7023017658360168599529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023017658360168599529 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P06LogValue.lo = N3.frac (748252622595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G011082P06LogValue.hi = N3.frac (748252622597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748252622595 : Int) * (2199023255552 : Int) = (748252622595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) = N3.frac (748252622595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748252622597 : Int) * (2199023255552 : Int) = (748252622597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) = N3.frac (748252622597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P06AtanValue.lo = N3.frac (1656362362759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G011082P06AtanValue.hi = N3.frac (1656362362761) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748252622595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450770632957 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450770632957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7023017658360168599529 : Int) * (-1450770632957 : Int) * (11012289272156889529212427304960000 : Int) = (-10188787773487369781815923582077253 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10188787773487369781815923582077253) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (1656362362759 : Int) * (8603350993872569944697208832 : Int) = (1171126928372996250466484375 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.lo) = N3.frac (1171126928372996250466484375) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012289272156889529212427304960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10188787773487369781815923582077253 : Int) * 8603350993872569944697208832 + (1171126928372996250466484375 : Int) * 11012289272156889529212427304960000) * (11012289272156889529212427304960000 : Int) = (-8689745305169934581218823582077253 : Int) * 11012289272156889529212427304960000 * 8603350993872569944697208832 := rfl
  have hBridge57 : ((q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.lo)) = N3.frac (-8689745305169934581218823582077253) (11012289272156889529212427304960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748252622597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450770632955 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450770632955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7023017658360168599529 : Int) * (-1450770632955 : Int) * (2202457854431377905842485460992000 : Int) = (-2037757554694664749299840648975639 : Int) * 5007809373708773605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2037757554694664749299840648975639) (2202457854431377905842485460992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (1656362362761 : Int) * (8603350993872569944697208832 : Int) = (1171126928374410345539765625 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.hi) = N3.frac (1171126928374410345539765625) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2202457854431377905842485460992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2037757554694664749299840648975639 : Int) * 8603350993872569944697208832 + (1171126928374410345539765625 : Int) * 2202457854431377905842485460992000) * (2202457854431377905842485460992000 : Int) = (-1737949061030815700841660648975639 : Int) * 2202457854431377905842485460992000 * 8603350993872569944697208832 := rfl
  have hBridge77 : ((q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.hi)) = N3.frac (-1737949061030815700841660648975639) (2202457854431377905842485460992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012289272156889529212427304960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-867619417664 : Int) * 11012289272156889529212427304960000 ≤ (-8689745305169934581218823582077253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10026262889523700099792553400860672 rfl
  have hInt80 : (-8689745305169934581218823582077253 : Int) * 1099511627776 < ((-867619417664 : Int)+1) * 11012289272156889529212427304960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 986026382633189429419873904099327 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.lo))) = N3.frac (-867619417664) 1099511627776 := root129_rdn_cert (-867619417664 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2202457854431377905842485460992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-867619417661 : Int)-1) * 2202457854431377905842485460992000 < (-1737949061030815700841660648975639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087125077837749774371272980955135 rfl
  have hInt84 : (-1737949061030815700841660648975639 : Int) * 1099511627776 ≤ (-867619417661 : Int) * 2202457854431377905842485460992000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1115332776593628131471212480036864 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.hi))) = N3.frac (-867619417661) 1099511627776 := root129_rup_cert (-867619417661 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P06.g.lo = N3.frac (-13556553401) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-867619417664 : Int) * 17179869184 = (-13556553401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.lo))) = q11EdgeS001G011082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P06.g.hi = N3.frac (-867619417661) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-867619417661 : Int) * 1099511627776 = (-867619417661 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P06AtanValue.hi))) = q11EdgeS001G011082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P06.l.lo = N3.frac (748252622595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748252622595 : Int) * 2199023255552 = (748252622595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.lo) = q11EdgeS001G011082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P06.l.hi = N3.frac (748252622597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748252622597 : Int) * 2199023255552 = (748252622597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P06LogValue.hi) = q11EdgeS001G011082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P06.a.lo = N3.frac (1656362362759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1656362362759 : Int) * 1099511627776 = (1656362362759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G011082P06AtanValue.lo = q11EdgeS001G011082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P06.a.hi = N3.frac (1656362362761) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1656362362761 : Int) * 1099511627776 = (1656362362761 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G011082P06AtanValue.hi = q11EdgeS001G011082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P06_exact : edge (q11EdgeS001G011082X - pinnedEdge 6) q11EdgeS001G011082Y = q11EdgeS001G011082P06 := by
  rw [q11EdgeS001G011082P06U_exact]
  exact q11EdgeS001G011082P06AtU_exact

end Li2Lean.P0.Q11Data
end
