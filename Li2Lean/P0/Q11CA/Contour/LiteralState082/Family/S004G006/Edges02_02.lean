/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P02U : Rat := ((2313072034895005221661 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082P02LogArgument : Rat := ((6055295398039464357722719603748455743598921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082P02AtanArgument : Rat := ((2313072034895005221661 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082P02U_exact : q11EdgeS004G006082X - pinnedEdge 2 = q11EdgeS004G006082P02U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (16 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (2313072034895005221661 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 2) = N3.frac (2313072034895005221661) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P02U = N3.frac (2313072034895005221661) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2313072034895005221661 : Int) * 1357548392963695445000 = (2313072034895005221661 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 2) = q11EdgeS004G006082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P02LogArgument_exact : q11EdgeS004G006082P02U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P02LogArgument := by
  have hBridge1 : q11EdgeS004G006082P02U = N3.frac (2313072034895005221661) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2313072034895005221661 : Int) * (2313072034895005221661 : Int) * (1842937639238312068403657790713748025000000 : Int) = (5350302238613320253817094603748455743598921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082P02U * q11EdgeS004G006082P02U) = N3.frac (5350302238613320253817094603748455743598921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02U ^ 2) = (q11EdgeS004G006082P02U * q11EdgeS004G006082P02U) := pow_two q11EdgeS004G006082P02U
  have hBridge8 : (q11EdgeS004G006082P02U ^ 2) = N3.frac (5350302238613320253817094603748455743598921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5350302238613320253817094603748455743598921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (6055295398039464357722719603748455743598921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P02U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (6055295398039464357722719603748455743598921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P02LogArgument = N3.frac (6055295398039464357722719603748455743598921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6055295398039464357722719603748455743598921 : Int) * 1842937639238312068403657790713748025000000 = (6055295398039464357722719603748455743598921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P02U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P02AtanArgument_exact : q11EdgeS004G006082P02U / q11EdgeS004G006082Y = q11EdgeS004G006082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P02U = N3.frac (2313072034895005221661) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2313072034895005221661 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (2313072034895005221661 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P02U / q11EdgeS004G006082Y) = N3.frac (2313072034895005221661) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P02AtanArgument = N3.frac (2313072034895005221661) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2313072034895005221661 : Int) * 839638707675000000000 = (2313072034895005221661 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P02U / q11EdgeS004G006082Y) = q11EdgeS004G006082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P02LogK : Int := 2
def q11EdgeS004G006082P02LogDown : Rat := ((225789914089 : Rat) / 274877906944)
def q11EdgeS004G006082P02LogUp : Rat := ((903159656357 : Rat) / 1099511627776)
def q11EdgeS004G006082P02LogY : Rat := ((-49087992855 : Rat) / 500667821033)
theorem q11EdgeS004G006082P02LogK_exact : logRed q11EdgeS004G006082P02LogArgument = q11EdgeS004G006082P02LogK := by
  have hBridge1 : q11EdgeS004G006082P02LogArgument = N3.frac (6055295398039464357722719603748455743598921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-348144162095066220309892564716540423960519 : Int) * 6055295398039464357722719603748455743598921 + (1143888809748248513483661864016411727368699 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P02LogArgument.num = (6055295398039464357722719603748455743598921 : Int) ∧ q11EdgeS004G006082P02LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (-348144162095066220309892564716540423960519) (1143888809748248513483661864016411727368699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6055295398039464357722719603748455743598921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6055295398039464357722719603748455743598921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6055295398039464357722719603748455743598921 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6055295398039464357722719603748455743598921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (6055295398039464357722719603748455743598921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P02LogArgument / pow2z (2 : Int)) = N3.frac (6055295398039464357722719603748455743598921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7371750556953248273614631162854992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7371750556953248273614631162854992099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6055295398039464357722719603748455743598921 : Int) * 3 ≤ (4 : Int) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11321116033694600021290365840174601169203237 rfl
  have hBridge42 : (q11EdgeS004G006082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7371750556953248273614631162854992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7371750556953248273614631162854992099999999 rfl
  have hInt45 : (2 : Int) * 7371750556953248273614631162854992100000000 ≤ (6055295398039464357722719603748455743598921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3422385080211896525938896485535383030796763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6055295398039464357722719603748455743598921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G006082P02LogDown_exact : rdn (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK) = q11EdgeS004G006082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogArgument = N3.frac (6055295398039464357722719603748455743598921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6055295398039464357722719603748455743598921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (6055295398039464357722719603748455743598921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK) = N3.frac (6055295398039464357722719603748455743598921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7371750556953248273614631162854992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (903159656356 : Int) * 7371750556953248273614631162854992100000000 ≤ (6055295398039464357722719603748455743598921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2845977891101244957286948995651333587229696 rfl
  have hInt18 : (6055295398039464357722719603748455743598921 : Int) * 1099511627776 < ((903159656356 : Int)+1) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4525772665852003316327682167203658512770303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK)) = N3.frac (903159656356) 1099511627776 := root129_rdn_cert (903159656356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P02LogDown = N3.frac (225789914089) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903159656356 : Int) * 274877906944 = (225789914089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK)) = q11EdgeS004G006082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P02LogUp_exact : rup (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK) = q11EdgeS004G006082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogArgument = N3.frac (6055295398039464357722719603748455743598921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6055295398039464357722719603748455743598921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (6055295398039464357722719603748455743598921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK) = N3.frac (6055295398039464357722719603748455743598921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7371750556953248273614631162854992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((903159656357 : Int)-1) * 7371750556953248273614631162854992100000000 < (6055295398039464357722719603748455743598921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2845977891101244957286948995651333587229695 rfl
  have hInt18 : (6055295398039464357722719603748455743598921 : Int) * 1099511627776 ≤ (903159656357 : Int) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4525772665852003316327682167203658512770304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK)) = N3.frac (903159656357) 1099511627776 := root129_rup_cert (903159656357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P02LogUp = N3.frac (903159656357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903159656357 : Int) * 1099511627776 = (903159656357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P02LogArgument / pow2z q11EdgeS004G006082P02LogK)) = q11EdgeS004G006082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P02LogY_exact : logCoordinate q11EdgeS004G006082P02LogDown = q11EdgeS004G006082P02LogY := by
  have hBridge1 : q11EdgeS004G006082P02LogDown = N3.frac (225789914089) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225789914089 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49087992855 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P02LogDown - (1 : Rat)) = N3.frac (-49087992855) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225789914089 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500667821033 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P02LogDown + (1 : Rat)) = N3.frac (500667821033) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49087992855 : Int) * 274877906944 * (500667821033 : Int) = (-49087992855 : Int) * 274877906944 * (500667821033 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P02LogDown - (1 : Rat)) / (q11EdgeS004G006082P02LogDown + (1 : Rat))) = N3.frac (-49087992855) (500667821033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P02LogDown = ((q11EdgeS004G006082P02LogDown - (1 : Rat)) / (q11EdgeS004G006082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P02LogDown = N3.frac (-49087992855) (500667821033) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt23 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49087992855 : Int) * 500667821033 = (-49087992855 : Int) * 500667821033 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P02LogDown = q11EdgeS004G006082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P02LogH0 : Rat := ((6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868 : Rat) / 6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143)
def q11EdgeS004G006082P02LogH1 : Rat := ((27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607 : Rat) / 82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061)
def q11EdgeS004G006082P02LogH2 : Rat := ((111017192514687727742754550854038147068590207845607032390860939440709408 : Rat) / 551272235496602837583183324981634005067583824119150833398178925343508915)
def q11EdgeS004G006082P02LogH3 : Rat := ((63308066828813095053441129797736469241807085221 : Rat) / 439842060628413201347250127454362448968798057447)
def q11EdgeS004G006082P02LogH4 : Rat := ((252639783325458733501564 : Rat) / 2256014403161389054683801)
def q11EdgeS004G006082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P02LogP1 : Rat := ((2409631042532531051025 : Rat) / 250668267017932117187089)
def q11EdgeS004G006082P02LogP2 : Rat := ((5806321761136412467041041156405791153550625 : Rat) / 62834580089773314478178589636337492709828293921)
def q11EdgeS004G006082P02LogP3 : Rat := ((13991093158566455307145197387946250330995631892898211491795640625 : Rat) / 15750635299902938216662380713760971573359537831975738097090826438385969)
def q11EdgeS004G006082P02LogP4 : Rat := ((33713372393846250472722793454235322582353950730505607743520998769344946916544437890625 : Rat) / 3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241)
def q11EdgeS004G006082P02LogP5 : Rat := ((81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625 : Rat) / 989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449)
def q11EdgeS004G006082P02LogP6 : Rat := ((195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625 : Rat) / 248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961)
theorem q11EdgeS004G006082P02LogH6_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 6 0 = q11EdgeS004G006082P02LogH6 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P02LogH5_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 5 1 = q11EdgeS004G006082P02LogH5 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2409631042532531051025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250668267017932117187089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH6)) = q11EdgeS004G006082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 5 0 q11EdgeS004G006082P02LogH6 q11EdgeS004G006082P02LogH5 q11EdgeS004G006082P02LogH6_exact hBridge32
theorem q11EdgeS004G006082P02LogH4_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 4 2 = q11EdgeS004G006082P02LogH4 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH4 = N3.frac (252639783325458733501564) (2256014403161389054683801) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2409631042532531051025 : Int) * (1 : Int) * (250668267017932117187089 : Int) = (219057367502957368275 : Int) * 250668267017932117187089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH5) = N3.frac (219057367502957368275) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2256014403161389054683801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250668267017932117187089 + (219057367502957368275 : Int) * 9) * (2256014403161389054683801 : Int) = (252639783325458733501564 : Int) * 9 * 250668267017932117187089 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH5)) = N3.frac (252639783325458733501564) (2256014403161389054683801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2256014403161389054683801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2256014403161389054683801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252639783325458733501564 : Int) * 2256014403161389054683801 = (252639783325458733501564 : Int) * 2256014403161389054683801 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH5)) = q11EdgeS004G006082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 4 1 q11EdgeS004G006082P02LogH5 q11EdgeS004G006082P02LogH4 q11EdgeS004G006082P02LogH5_exact hBridge32
theorem q11EdgeS004G006082P02LogH3_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 3 3 = q11EdgeS004G006082P02LogH3 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH3 = N3.frac (63308066828813095053441129797736469241807085221) (439842060628413201347250127454362448968798057447) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P02LogH4 = N3.frac (252639783325458733501564) (2256014403161389054683801) := rfl
  have hInt19 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2256014403161389054683801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62834580089773314478178589636337492709828293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2409631042532531051025 : Int) * (252639783325458733501564 : Int) * (62834580089773314478178589636337492709828293921 : Int) = (67640962719968653608934308771282361711255900 : Int) * 250668267017932117187089 * 2256014403161389054683801 := rfl
  have hBridge23 : ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH4) = N3.frac (67640962719968653608934308771282361711255900) (62834580089773314478178589636337492709828293921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62834580089773314478178589636337492709828293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (439842060628413201347250127454362448968798057447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62834580089773314478178589636337492709828293921 + (67640962719968653608934308771282361711255900 : Int) * 7) * (439842060628413201347250127454362448968798057447 : Int) = (63308066828813095053441129797736469241807085221 : Int) * 7 * 62834580089773314478178589636337492709828293921 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH4)) = N3.frac (63308066828813095053441129797736469241807085221) (439842060628413201347250127454362448968798057447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439842060628413201347250127454362448968798057447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439842060628413201347250127454362448968798057447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63308066828813095053441129797736469241807085221 : Int) * 439842060628413201347250127454362448968798057447 = (63308066828813095053441129797736469241807085221 : Int) * 439842060628413201347250127454362448968798057447 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH4)) = q11EdgeS004G006082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 3 2 q11EdgeS004G006082P02LogH4 q11EdgeS004G006082P02LogH3 q11EdgeS004G006082P02LogH4_exact hBridge32
theorem q11EdgeS004G006082P02LogH2_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 2 4 = q11EdgeS004G006082P02LogH2 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH2 = N3.frac (111017192514687727742754550854038147068590207845607032390860939440709408) (551272235496602837583183324981634005067583824119150833398178925343508915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P02LogH3 = N3.frac (63308066828813095053441129797736469241807085221) (439842060628413201347250127454362448968798057447) := rfl
  have hInt19 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (439842060628413201347250127454362448968798057447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110254447099320567516636664996326801013516764823830166679635785068701783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2409631042532531051025 : Int) * (63308066828813095053441129797736469241807085221 : Int) * (110254447099320567516636664996326801013516764823830166679635785068701783 : Int) = (152549083073432045223577171542269211014688604355373142245030874401525 : Int) * 250668267017932117187089 * 439842060628413201347250127454362448968798057447 := rfl
  have hBridge23 : ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH3) = N3.frac (152549083073432045223577171542269211014688604355373142245030874401525) (110254447099320567516636664996326801013516764823830166679635785068701783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110254447099320567516636664996326801013516764823830166679635785068701783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551272235496602837583183324981634005067583824119150833398178925343508915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110254447099320567516636664996326801013516764823830166679635785068701783 + (152549083073432045223577171542269211014688604355373142245030874401525 : Int) * 5) * (551272235496602837583183324981634005067583824119150833398178925343508915 : Int) = (111017192514687727742754550854038147068590207845607032390860939440709408 : Int) * 5 * 110254447099320567516636664996326801013516764823830166679635785068701783 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH3)) = N3.frac (111017192514687727742754550854038147068590207845607032390860939440709408) (551272235496602837583183324981634005067583824119150833398178925343508915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551272235496602837583183324981634005067583824119150833398178925343508915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551272235496602837583183324981634005067583824119150833398178925343508915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111017192514687727742754550854038147068590207845607032390860939440709408 : Int) * 551272235496602837583183324981634005067583824119150833398178925343508915 = (111017192514687727742754550854038147068590207845607032390860939440709408 : Int) * 551272235496602837583183324981634005067583824119150833398178925343508915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH3)) = q11EdgeS004G006082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 2 3 q11EdgeS004G006082P02LogH3 q11EdgeS004G006082P02LogH2 q11EdgeS004G006082P02LogH3_exact hBridge32
theorem q11EdgeS004G006082P02LogH1_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 1 5 = q11EdgeS004G006082P02LogH1 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH1 = N3.frac (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607) (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P02LogH2 = N3.frac (111017192514687727742754550854038147068590207845607032390860939440709408) (551272235496602837583183324981634005067583824119150833398178925343508915) := rfl
  have hInt19 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551272235496602837583183324981634005067583824119150833398178925343508915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27637291185406959202634527773868314355036064797343954267005691385510244353585253803582958879687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2409631042532531051025 : Int) * (111017192514687727742754550854038147068590207845607032390860939440709408 : Int) * (27637291185406959202634527773868314355036064797343954267005691385510244353585253803582958879687 : Int) = (53502094667640338383415474945835212404707802765177302946312462133970380540644598542769108640 : Int) * 250668267017932117187089 * 551272235496602837583183324981634005067583824119150833398178925343508915 := rfl
  have hBridge23 : ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH2) = N3.frac (53502094667640338383415474945835212404707802765177302946312462133970380540644598542769108640) (27637291185406959202634527773868314355036064797343954267005691385510244353585253803582958879687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27637291185406959202634527773868314355036064797343954267005691385510244353585253803582958879687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27637291185406959202634527773868314355036064797343954267005691385510244353585253803582958879687 + (53502094667640338383415474945835212404707802765177302946312462133970380540644598542769108640 : Int) * 3) * (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 : Int) = (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607 : Int) * 3 * 27637291185406959202634527773868314355036064797343954267005691385510244353585253803582958879687 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH2)) = N3.frac (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607) (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607 : Int) * 82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 = (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607 : Int) * 82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH2)) = q11EdgeS004G006082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 1 4 q11EdgeS004G006082P02LogH2 q11EdgeS004G006082P02LogH1 q11EdgeS004G006082P02LogH2_exact hBridge32
theorem q11EdgeS004G006082P02LogH0_exact : hsum (q11EdgeS004G006082P02LogY ^ 2) 0 6 = q11EdgeS004G006082P02LogH0 := by
  have hBridge1 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt2 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge6 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge8 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P02LogH0 = N3.frac (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868) (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P02LogH1 = N3.frac (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607) (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061) := rfl
  have hInt19 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2409631042532531051025 : Int) * (27797797469409880217784774198705819992250188205639486175844628771912155495207187599211266205607 : Int) * (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) = (22327478565440761032280280394352833926889788481969545143382780821076455235129818875137611575832834568662319819365725 : Int) * 250668267017932117187089 * 82911873556220877607903583321604943065108194392031862801017074156530733060755761410748876639061 := rfl
  have hBridge23 : ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH1) = N3.frac (22327478565440761032280280394352833926889788481969545143382780821076455235129818875137611575832834568662319819365725) (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 + (22327478565440761032280280394352833926889788481969545143382780821076455235129818875137611575832834568662319819365725 : Int) * 1) * (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) = (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868 : Int) * 1 * 6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH1)) = N3.frac (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868) (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868 : Int) * 6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 = (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868 : Int) * 6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P02LogY ^ 2) * q11EdgeS004G006082P02LogH1)) = q11EdgeS004G006082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 0 5 q11EdgeS004G006082P02LogH1 q11EdgeS004G006082P02LogH0 q11EdgeS004G006082P02LogH1_exact hBridge32
theorem q11EdgeS004G006082P02LogP0_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P02LogP0 := by
  have hBridge1 : q11EdgeS004G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P02LogP1_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P02LogP1 := by
  have hBridge1 : q11EdgeS004G006082P02LogP1 = N3.frac (2409631042532531051025) (250668267017932117187089) := rfl
  have hBridge2 : q11EdgeS004G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt4 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge8 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge10 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2409631042532531051025 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 1 * 250668267017932117187089 := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogP0 * (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2409631042532531051025 : Int) * 250668267017932117187089 = (2409631042532531051025 : Int) * 250668267017932117187089 := rfl
  have hBridge19 : (q11EdgeS004G006082P02LogP0 * (q11EdgeS004G006082P02LogY ^ 2)) = q11EdgeS004G006082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 0 q11EdgeS004G006082P02LogP0 q11EdgeS004G006082P02LogP1 q11EdgeS004G006082P02LogP0_exact hBridge19
theorem q11EdgeS004G006082P02LogP2_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P02LogP2 := by
  have hBridge1 : q11EdgeS004G006082P02LogP2 = N3.frac (5806321761136412467041041156405791153550625) (62834580089773314478178589636337492709828293921) := rfl
  have hBridge2 : q11EdgeS004G006082P02LogP1 = N3.frac (2409631042532531051025) (250668267017932117187089) := rfl
  have hBridge3 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt4 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge8 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge10 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge9.trans hBridge8
  have hInt11 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62834580089773314478178589636337492709828293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2409631042532531051025 : Int) * (2409631042532531051025 : Int) * (62834580089773314478178589636337492709828293921 : Int) = (5806321761136412467041041156405791153550625 : Int) * 250668267017932117187089 * 250668267017932117187089 := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogP1 * (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (5806321761136412467041041156405791153550625) (62834580089773314478178589636337492709828293921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62834580089773314478178589636337492709828293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62834580089773314478178589636337492709828293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5806321761136412467041041156405791153550625 : Int) * 62834580089773314478178589636337492709828293921 = (5806321761136412467041041156405791153550625 : Int) * 62834580089773314478178589636337492709828293921 := rfl
  have hBridge19 : (q11EdgeS004G006082P02LogP1 * (q11EdgeS004G006082P02LogY ^ 2)) = q11EdgeS004G006082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 1 q11EdgeS004G006082P02LogP1 q11EdgeS004G006082P02LogP2 q11EdgeS004G006082P02LogP1_exact hBridge19
theorem q11EdgeS004G006082P02LogP3_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P02LogP3 := by
  have hBridge1 : q11EdgeS004G006082P02LogP3 = N3.frac (13991093158566455307145197387946250330995631892898211491795640625) (15750635299902938216662380713760971573359537831975738097090826438385969) := rfl
  have hBridge2 : q11EdgeS004G006082P02LogP2 = N3.frac (5806321761136412467041041156405791153550625) (62834580089773314478178589636337492709828293921) := rfl
  have hBridge3 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt4 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge8 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge10 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge9.trans hBridge8
  have hInt11 : (62834580089773314478178589636337492709828293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15750635299902938216662380713760971573359537831975738097090826438385969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5806321761136412467041041156405791153550625 : Int) * (2409631042532531051025 : Int) * (15750635299902938216662380713760971573359537831975738097090826438385969 : Int) = (13991093158566455307145197387946250330995631892898211491795640625 : Int) * 62834580089773314478178589636337492709828293921 * 250668267017932117187089 := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogP2 * (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (13991093158566455307145197387946250330995631892898211491795640625) (15750635299902938216662380713760971573359537831975738097090826438385969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15750635299902938216662380713760971573359537831975738097090826438385969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15750635299902938216662380713760971573359537831975738097090826438385969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13991093158566455307145197387946250330995631892898211491795640625 : Int) * 15750635299902938216662380713760971573359537831975738097090826438385969 = (13991093158566455307145197387946250330995631892898211491795640625 : Int) * 15750635299902938216662380713760971573359537831975738097090826438385969 := rfl
  have hBridge19 : (q11EdgeS004G006082P02LogP2 * (q11EdgeS004G006082P02LogY ^ 2)) = q11EdgeS004G006082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 2 q11EdgeS004G006082P02LogP2 q11EdgeS004G006082P02LogP3 q11EdgeS004G006082P02LogP2_exact hBridge19
theorem q11EdgeS004G006082P02LogP4_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P02LogP4 := by
  have hBridge1 : q11EdgeS004G006082P02LogP4 = N3.frac (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625) (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241) := rfl
  have hBridge2 : q11EdgeS004G006082P02LogP3 = N3.frac (13991093158566455307145197387946250330995631892898211491795640625) (15750635299902938216662380713760971573359537831975738097090826438385969) := rfl
  have hBridge3 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt4 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge8 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge10 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge9.trans hBridge8
  have hInt11 : (15750635299902938216662380713760971573359537831975738097090826438385969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13991093158566455307145197387946250330995631892898211491795640625 : Int) * (2409631042532531051025 : Int) * (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 : Int) = (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625 : Int) * 15750635299902938216662380713760971573359537831975738097090826438385969 * 250668267017932117187089 := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogP3 * (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625) (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625 : Int) * 3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 = (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625 : Int) * 3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 := rfl
  have hBridge19 : (q11EdgeS004G006082P02LogP3 * (q11EdgeS004G006082P02LogY ^ 2)) = q11EdgeS004G006082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 3 q11EdgeS004G006082P02LogP3 q11EdgeS004G006082P02LogP4 q11EdgeS004G006082P02LogP3_exact hBridge19
theorem q11EdgeS004G006082P02LogP5_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P02LogP5 := by
  have hBridge1 : q11EdgeS004G006082P02LogP5 = N3.frac (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625) (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449) := rfl
  have hBridge2 : q11EdgeS004G006082P02LogP4 = N3.frac (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625) (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241) := rfl
  have hBridge3 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt4 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge8 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge10 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge9.trans hBridge8
  have hInt11 : (3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33713372393846250472722793454235322582353950730505607743520998769344946916544437890625 : Int) * (2409631042532531051025 : Int) * (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 : Int) = (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625 : Int) * 3948184455058137028947789681981187765005152113906279181000813055072892050512179114797565554241 * 250668267017932117187089 := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogP4 * (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625) (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625 : Int) * 989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 = (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625 : Int) * 989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 := rfl
  have hBridge19 : (q11EdgeS004G006082P02LogP4 * (q11EdgeS004G006082P02LogY ^ 2)) = q11EdgeS004G006082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 4 q11EdgeS004G006082P02LogP4 q11EdgeS004G006082P02LogP5 q11EdgeS004G006082P02LogP4_exact hBridge19
theorem q11EdgeS004G006082P02LogP6_exact : (q11EdgeS004G006082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P02LogP6 := by
  have hBridge1 : q11EdgeS004G006082P02LogP6 = N3.frac (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625) (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961) := rfl
  have hBridge2 : q11EdgeS004G006082P02LogP5 = N3.frac (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625) (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449) := rfl
  have hBridge3 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hInt4 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge8 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge10 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge9.trans hBridge8
  have hInt11 : (989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81236788668671192548872181374774311958981607684025755274940990834770998204744657045931243252262365244140625 : Int) * (2409631042532531051025 : Int) * (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 : Int) = (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625 : Int) * 989684555216561899619216909580201413732937201077492933796066763253080031472920058538586419950265425589181200174394449 * 250668267017932117187089 := rfl
  have hBridge15 : (q11EdgeS004G006082P02LogP5 * (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625) (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625 : Int) * 248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 = (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625 : Int) * 248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 := rfl
  have hBridge19 : (q11EdgeS004G006082P02LogP5 * (q11EdgeS004G006082P02LogY ^ 2)) = q11EdgeS004G006082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02LogY ^ 2) 5 q11EdgeS004G006082P02LogP5 q11EdgeS004G006082P02LogP6 q11EdgeS004G006082P02LogP5_exact hBridge19
def q11EdgeS004G006082P02LogPositive : QI := ⟨((653974298989 : Rat) / 549755813888), ((326987149495 : Rat) / 274877906944)⟩
theorem q11EdgeS004G006082P02LogPositive_exact : logPos q11EdgeS004G006082P02LogArgument q11EdgeS004G006082P02LogK = q11EdgeS004G006082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P02LogArgument q11EdgeS004G006082P02LogK q11EdgeS004G006082P02LogDown q11EdgeS004G006082P02LogUp q11EdgeS004G006082P02LogY q11EdgeS004G006082P02LogH0 q11EdgeS004G006082P02LogP6 q11EdgeS004G006082P02LogPositive
    q11EdgeS004G006082P02LogDown_exact q11EdgeS004G006082P02LogUp_exact q11EdgeS004G006082P02LogY_exact q11EdgeS004G006082P02LogH0_exact q11EdgeS004G006082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P02LogDown = N3.frac (225789914089) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G006082P02LogUp = N3.frac (903159656357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082P02LogY = N3.frac (-49087992855) (500667821033) := rfl
  have hBridge7 : q11EdgeS004G006082P02LogH0 = N3.frac (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868) (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143) := rfl
  have hBridge8 : q11EdgeS004G006082P02LogP6 = N3.frac (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625) (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225789914089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225789914088 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500667821033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500667821032 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49087992855 : Int) * 1 < (0 : Int) * 500667821033 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49087992854 rfl
  have hBridge16 : q11EdgeS004G006082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082P02LogY) = N3.frac (49087992855) (500667821033) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49087992855) (500667821033))
  have hInt18 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49087992855 : Int) * (6950119365081374058366798647455762730057450196024420081715850123592636675545570228645242551227690813692930721040126868 : Int) * (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) = (-341167409734511626270691764975532144821635408961965082376786167007166216059791904610638382684406858140707719398427745864677528140 : Int) * 500667821033 * 6927791886515933297334518367061409896130560407542450536572467342771560220310440409770104939651857979124268401220761143 := rfl
  have hBridge22 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0) = N3.frac (-341167409734511626270691764975532144821635408961965082376786167007166216059791904610638382684406858140707719398427745864677528140) (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-341167409734511626270691764975532144821635408961965082376786167007166216059791904610638382684406858140707719398427745864677528140 : Int) * (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) = (-682334819469023252541383529951064289643270817923930164753572334014332432119583809221276765368813716281415438796855491729355056280 : Int) * 1 * 3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) = N3.frac (-682334819469023252541383529951064289643270817923930164753572334014332432119583809221276765368813716281415438796855491729355056280) (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124206930894941438820161963583792165540690149438050894830877827176890243134800935144747700089954575094340008953190641530241203774513900299774001534256713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49087992855 : Int) * (195750687771685070908544790989101469266446906352181889666611507793435453929574489090681003896727368689635375185795887754150390625 : Int) * (124206930894941438820161963583792165540690149438050894830877827176890243134800935144747700089954575094340008953190641530241203774513900299774001534256713 : Int) = (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * 500667821033 * 248082512350548520498172504694190188200215634045000425356661404328840252731060194908397585348265181951542393911490753729031866223045816068961 := rfl
  have hBridge32 : ((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) = N3.frac (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375) (124206930894941438820161963583792165540690149438050894830877827176890243134800935144747700089954575094340008953190641530241203774513900299774001534256713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500667821033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49087992855 : Int) * (-49087992855 : Int) * (250668267017932117187089 : Int) = (2409631042532531051025 : Int) * 500667821033 * 500667821033 := rfl
  have hBridge37 : (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) = N3.frac (2409631042532531051025) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082P02LogY ^ 2) = (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogY) := pow_two q11EdgeS004G006082P02LogY
  have hBridge39 : (q11EdgeS004G006082P02LogY ^ 2) = N3.frac (2409631042532531051025) (250668267017932117187089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250668267017932117187089 - (2409631042532531051025 : Int) * 1) * (250668267017932117187089 : Int) = (248258635975399586136064 : Int) * 1 * 250668267017932117187089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2)) = N3.frac (248258635975399586136064) (250668267017932117187089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (124206930894941438820161963583792165540690149438050894830877827176890243134800935144747700089954575094340008953190641530241203774513900299774001534256713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250668267017932117187089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (123012950979004439936152182265599880177986022038074030269468358123976356887204408541618241321549200897852711356988414601707864531358241056917788754444288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (248258635975399586136064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * 250668267017932117187089 * (123012950979004439936152182265599880177986022038074030269468358123976356887204408541618241321549200897852711356988414601707864531358241056917788754444288 : Int) = (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * 124206930894941438820161963583792165540690149438050894830877827176890243134800935144747700089954575094340008953190641530241203774513900299774001534256713 * (248258635975399586136064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))) = N3.frac (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375) (123012950979004439936152182265599880177986022038074030269468358123976356887204408541618241321549200897852711356988414601707864531358241056917788754444288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (123012950979004439936152182265599880177986022038074030269468358123976356887204408541618241321549200897852711356988414601707864531358241056917788754444288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * (61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 : Int) = (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * 1 * 123012950979004439936152182265599880177986022038074030269468358123976356887204408541618241321549200897852711356988414601707864531358241056917788754444288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2)))) = N3.frac (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375) (61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G006082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((903159656357 : Int) * 274877906944 - (225789914089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G006082P02LogUp - q11EdgeS004G006082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (903159656356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225789914089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (903159656356 : Int) = (1 : Int) * 1099511627776 * (225789914089 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082P02LogUp - q11EdgeS004G006082P02LogDown) / q11EdgeS004G006082P02LogDown) = N3.frac (1) (903159656356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-682334819469023252541383529951064289643270817923930164753572334014332432119583809221276765368813716281415438796855491729355056280 : Int) * 61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 - (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * 3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719) * (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) = (-84697755780017382046286575381726961785089926964053795200787690200850365463137210382906720828521893133637222801019705732847314500606783499192001441731585 : Int) * 3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 * 61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) = N3.frac (-84697755780017382046286575381726961785089926964053795200787690200850365463137210382906720828521893133637222801019705732847314500606783499192001441731585) (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-84697755780017382046286575381726961785089926964053795200787690200850365463137210382906720828521893133637222801019705732847314500606783499192001441731585 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008) * (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 : Int) = (244219210254751424544303197989777418066334806771932520285082409080089347564165274759108589169672749859031199327418498557011588192742947655164462014360780805218758176011 : Int) * 430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogK : Rat) * L2.lo)) = N3.frac (244219210254751424544303197989777418066334806771932520285082409080089347564165274759108589169672749859031199327418498557011588192742947655164462014360780805218758176011) (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-682334819469023252541383529951064289643270817923930164753572334014332432119583809221276765368813716281415438796855491729355056280 : Int) * 61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 + (9609008362697812632068815058520481306221347830252758713615024026624936378398634193673624566366780232119772009675592835564116371595458984375 : Int) * 3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719) * (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) = (-84697755779882855929208806004877998374270640225766696331164151578859755126764461273609139949810462389708087877770028924711856200908885869989665015950335 : Int) * 3468522468392028738012844217733153371996550537325459168594918900805988578584569630780190084599245696018122261969453078667564520719 * 61506475489502219968076091132799940088993011019037015134734179061988178443602204270809120660774600448926355678494207300853932265679120528458894377222144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) = N3.frac (-84697755779882855929208806004877998374270640225766696331164151578859755126764461273609139949810462389708087877770028924711856200908885869989665015950335) (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (903159656356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-84697755779882855929208806004877998374270640225766696331164151578859755126764461273609139949810462389708087877770028924711856200908885869989665015950335 : Int) * 903159656356 + (1 : Int) * 430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008) * (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) = (-84697755779406145831058887376498564200091229122161022514120181196866202264340973626058091868708519625611536404788697963480229144144607314071008394963967 : Int) * 430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 * 903159656356 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogUp - q11EdgeS004G006082P02LogDown) / q11EdgeS004G006082P02LogDown)) = N3.frac (-84697755779406145831058887376498564200091229122161022514120181196866202264340973626058091868708519625611536404788697963480229144144607314071008394963967) (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-84697755779406145831058887376498564200091229122161022514120181196866202264340973626058091868708519625611536404788697963480229144144607314071008394963967 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008) * (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 : Int) = (244219210255042884684573802439088402041054695038377666773230817568482502381118225839295654035750079670040136250198464995139131802343536972168164225019391000091816743669 : Int) * 430545328426515539776532637929599580622951077133259105943139253433917249105215429895663844625422203142484489749459451105977525859753843699212260640555008 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogUp - q11EdgeS004G006082P02LogDown) / q11EdgeS004G006082P02LogDown)) + ((q11EdgeS004G006082P02LogK : Rat) * L2.hi)) = N3.frac (244219210255042884684573802439088402041054695038377666773230817568482502381118225839295654035750079670040136250198464995139131802343536972168164225019391000091816743669) (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1307948597978 : Int) * 205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 ≤ (244219210254751424544303197989777418066334806771932520285082409080089347564165274759108589169672749859031199327418498557011588192742947655164462014360780805218758176011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80728750888606712053006284845718064330367680181421750226918114933757008674944950950902138013887791958363167339712637584254766863093489541652774768412797875163324481536 rfl
  have hInt115 : (244219210254751424544303197989777418066334806771932520285082409080089347564165274759108589169672749859031199327418498557011588192742947655164462014360780805218758176011 : Int) * 1099511627776 < ((1307948597978 : Int)+1) * 205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124571259995924089613507462335983395851322095825877246671322572166613994049328458842791330378208824377736690824816901097718464385644724807718305935587202124836675518463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogK : Rat) * L2.lo))) = N3.frac (1307948597978) 1099511627776 := root129_rdn_cert (1307948597978 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1307948597980 : Int)-1) * 205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 < (244219210255042884684573802439088402041054695038377666773230817568482502381118225839295654035750079670040136250198464995139131802343536972168164225019391000091816743669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195892553264829497571840609344531385628623720372949262665610683277300568534048734637593014015837856471372622643447362594652156761971967851899846459157993288593932550143 rfl
  have hInt119 : (244219210255042884684573802439088402041054695038377666773230817568482502381118225839295654035750079670040136250198464995139131802343536972168164225019391000091816743669 : Int) * 1099511627776 ≤ (1307948597980 : Int) * 205300010884530801666513747181701460181689776007298996898240687100371002724273409793693468392096616336099858164529538681973231248738214349371080704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9407457619701304094673137837170074553066055634349734232630003823070434190224675156100454376258759864727235521082176087321074486766246497471234244842006711406067449856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogUp - q11EdgeS004G006082P02LogDown) / q11EdgeS004G006082P02LogDown)) + ((q11EdgeS004G006082P02LogK : Rat) * L2.hi))) = N3.frac (1307948597980) 1099511627776 := root129_rup_cert (1307948597980 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082P02LogPositive.lo = N3.frac (653974298989) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G006082P02LogPositive.hi = N3.frac (326987149495) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1307948597978 : Int) * 549755813888 = (653974298989 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogK : Rat) * L2.lo))) = q11EdgeS004G006082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1307948597980 : Int) * 274877906944 = (326987149495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082P02LogY * q11EdgeS004G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P02LogY) * q11EdgeS004G006082P02LogP6) / ((1 : Rat) - (q11EdgeS004G006082P02LogY ^ 2))))) + ((q11EdgeS004G006082P02LogUp - q11EdgeS004G006082P02LogDown) / q11EdgeS004G006082P02LogDown)) + ((q11EdgeS004G006082P02LogK : Rat) * L2.hi))) = q11EdgeS004G006082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082P02LogValue : QI := ⟨((653974298989 : Rat) / 549755813888), ((326987149495 : Rat) / 274877906944)⟩
theorem q11EdgeS004G006082P02LogValue_exact : logI q11EdgeS004G006082P02LogArgument = q11EdgeS004G006082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P02LogArgument q11EdgeS004G006082P02LogK q11EdgeS004G006082P02LogPositive q11EdgeS004G006082P02LogValue q11EdgeS004G006082P02LogK_exact q11EdgeS004G006082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P02LogArgument = N3.frac (6055295398039464357722719603748455743598921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (6055295398039464357722719603748455743598921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6055295398039464357722719603748455743598920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P02LogPositive.lo = N3.frac (653974298989) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G006082P02LogPositive.hi = N3.frac (326987149495) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G006082P02LogValue.lo = N3.frac (653974298989) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G006082P02LogValue.hi = N3.frac (326987149495) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (653974298989 : Int) * 549755813888 = (653974298989 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G006082P02LogPositive.lo = q11EdgeS004G006082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326987149495 : Int) * 274877906944 = (326987149495 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G006082P02LogPositive.hi = q11EdgeS004G006082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P02AtanMagnitude : Rat := ((2313072034895005221661 : Rat) / 839638707675000000000)
def q11EdgeS004G006082P02AtanReduced : Rat := ((839638707675000000000 : Rat) / 2313072034895005221661)
def q11EdgeS004G006082P02AtanRatio : Rat := ((1045482795804994778339 : Rat) / 10091926847255020886644)
def q11EdgeS004G006082P02AtanDown : Rat := ((113904956707 : Rat) / 1099511627776)
def q11EdgeS004G006082P02AtanUp : Rat := ((28476239177 : Rat) / 274877906944)
def q11EdgeS004G006082P02AtanIndex : Nat := 1
theorem q11EdgeS004G006082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P02AtanArgument = q11EdgeS004G006082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P02AtanArgument = N3.frac (2313072034895005221661) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (2313072034895005221661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2313072034895005221661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P02AtanMagnitude = N3.frac (2313072034895005221661) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2313072034895005221661 : Int) * 839638707675000000000 = (2313072034895005221661 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082P02AtanArgument = q11EdgeS004G006082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P02AtanMagnitude = q11EdgeS004G006082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P02AtanMagnitude = N3.frac (2313072034895005221661) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (2313072034895005221661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1473433327220005221660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (2313072034895005221661 : Int) = (839638707675000000000 : Int) * 1 * (2313072034895005221661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P02AtanMagnitude) = N3.frac (839638707675000000000) (2313072034895005221661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P02AtanReduced = N3.frac (839638707675000000000) (2313072034895005221661) := rfl
  have hInt14 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 2313072034895005221661 = (839638707675000000000 : Int) * 2313072034895005221661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P02AtanMagnitude) = q11EdgeS004G006082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P02AtanIndex_exact : atIdx q11EdgeS004G006082P02AtanReduced = q11EdgeS004G006082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P02AtanReduced = N3.frac (839638707675000000000) (2313072034895005221661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2313072034895005221661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2313072034895005221660 rfl
  have hInt12 : (1 : Int) * 2313072034895005221661 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4404037626504994778339 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2313072034895005221661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2313072034895005221660 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (839638707675000000000 : Int) * 8 < (3 : Int) * 2313072034895005221661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222106443285015664982 rfl
  have hBridge25 : q11EdgeS004G006082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082P02AtanIndex]
theorem q11EdgeS004G006082P02AtanRatio_exact : (q11EdgeS004G006082P02AtanReduced - (q11EdgeS004G006082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P02AtanReduced * ((q11EdgeS004G006082P02AtanIndex : Rat) / 4)) = q11EdgeS004G006082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P02AtanReduced = N3.frac (839638707675000000000) (2313072034895005221661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9252288139580020886644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 4 - (1 : Int) * 2313072034895005221661) * (9252288139580020886644 : Int) = (1045482795804994778339 : Int) * 2313072034895005221661 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082P02AtanReduced - ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1045482795804994778339) (9252288139580020886644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (1 : Int) * (2313072034895005221661 : Int) = (209909676918750000000 : Int) * 2313072034895005221661 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082P02AtanReduced * ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (209909676918750000000) (2313072034895005221661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2313072034895005221661 + (209909676918750000000 : Int) * 1) * (2313072034895005221661 : Int) = (2522981711813755221661 : Int) * 1 * 2313072034895005221661 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P02AtanReduced * ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2522981711813755221661) (2313072034895005221661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9252288139580020886644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2313072034895005221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10091926847255020886644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2522981711813755221661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1045482795804994778339 : Int) * 2313072034895005221661 * (10091926847255020886644 : Int) = (1045482795804994778339 : Int) * 9252288139580020886644 * (2522981711813755221661 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P02AtanReduced - ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P02AtanReduced * ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1045482795804994778339) (10091926847255020886644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P02AtanRatio = N3.frac (1045482795804994778339) (10091926847255020886644) := rfl
  have hInt35 : (10091926847255020886644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10091926847255020886644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1045482795804994778339 : Int) * 10091926847255020886644 = (1045482795804994778339 : Int) * 10091926847255020886644 := rfl
  have hBridge38 : ((q11EdgeS004G006082P02AtanReduced - ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P02AtanReduced * ((q11EdgeS004G006082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P02AtanDown_exact : rdn q11EdgeS004G006082P02AtanRatio = q11EdgeS004G006082P02AtanDown := by
  have hBridge1 : q11EdgeS004G006082P02AtanRatio = N3.frac (1045482795804994778339) (10091926847255020886644) := rfl
  have hInt2 : 0 < (10091926847255020886644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113904956707 : Int) * 10091926847255020886644 ≤ (1045482795804994778339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 559077121128621022756 rfl
  have hInt4 : (1045482795804994778339 : Int) * 1099511627776 < ((113904956707 : Int)+1) * 10091926847255020886644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9532849726126399863887 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P02AtanRatio) = N3.frac (113904956707) 1099511627776 := root129_rdn_cert (113904956707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113904956707 : Int) * 1099511627776 = (113904956707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P02AtanRatio) = q11EdgeS004G006082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P02AtanUp_exact : rup q11EdgeS004G006082P02AtanRatio = q11EdgeS004G006082P02AtanUp := by
  have hBridge1 : q11EdgeS004G006082P02AtanRatio = N3.frac (1045482795804994778339) (10091926847255020886644) := rfl
  have hInt2 : 0 < (10091926847255020886644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113904956708 : Int)-1) * 10091926847255020886644 < (1045482795804994778339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559077121128621022755 rfl
  have hInt4 : (1045482795804994778339 : Int) * 1099511627776 ≤ (113904956708 : Int) * 10091926847255020886644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9532849726126399863888 rfl
  have hBridge5 : (rup q11EdgeS004G006082P02AtanRatio) = N3.frac (113904956708) 1099511627776 := root129_rup_cert (113904956708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P02AtanUp = N3.frac (28476239177) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113904956708 : Int) * 274877906944 = (28476239177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P02AtanRatio) = q11EdgeS004G006082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P02AtanH0 : Rat := ((8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G006082P02AtanH1 : Rat := ((2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G006082P02AtanH2 : Rat := ((1215116477585783600824715180162511084062131358769940672638321401648491441213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G006082P02AtanH3 : Rat := ((143491521057137977551002482599881790873304467747439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082P02AtanH4 : Rat := ((13181414963299109023213295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P02AtanP1 : Rat := ((12974339162423544283849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082P02AtanP2 : Rat := ((168333476701597276621746039349457162282254801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082P02AtanP3 : Rat := ((2184015619116444815863457044351221240336265769922558146090487009049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082P02AtanP4 : Rat := ((28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082P02AtanP5 : Rat := ((367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082P02AtanP6 : Rat := ((4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082P02AtanH6_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 6 0 = q11EdgeS004G006082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P02AtanH5_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 5 1 = q11EdgeS004G006082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12974339162423544283849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH6)) = q11EdgeS004G006082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P02AtanDown ^ 2) 5 0 q11EdgeS004G006082P02AtanH6 q11EdgeS004G006082P02AtanH5 q11EdgeS004G006082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04ebc3c9e8603e1a : q11EdgeS004G006082P02AtanH4 = N3.frac (13181414963299109023213295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanH4_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 4 2 = q11EdgeS004G006082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH4 = N3.frac (13181414963299109023213295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04ebc3c9e8603e1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12974339162423544283849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12974339162423544283849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH5) = N3.frac (-12974339162423544283849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12974339162423544283849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13181414963299109023213295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH5)) = N3.frac (13181414963299109023213295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13181414963299109023213295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13181414963299109023213295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH5)) = q11EdgeS004G006082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P02AtanDown ^ 2) 4 1 q11EdgeS004G006082P02AtanH5 q11EdgeS004G006082P02AtanH4 q11EdgeS004G006082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_757996147ddbc91d : q11EdgeS004G006082P02AtanH3 = N3.frac (143491521057137977551002482599881790873304467747439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanH3_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 3 3 = q11EdgeS004G006082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH3 = N3.frac (143491521057137977551002482599881790873304467747439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_757996147ddbc91d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P02AtanH4 = N3.frac (13181414963299109023213295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04ebc3c9e8603e1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12974339162423544283849 : Int) * (13181414963299109023213295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-171020148374487335880330834147175438947550572455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH4) = N3.frac (-171020148374487335880330834147175438947550572455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-171020148374487335880330834147175438947550572455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143491521057137977551002482599881790873304467747439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH4)) = N3.frac (143491521057137977551002482599881790873304467747439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143491521057137977551002482599881790873304467747439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143491521057137977551002482599881790873304467747439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH4)) = q11EdgeS004G006082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P02AtanDown ^ 2) 3 2 q11EdgeS004G006082P02AtanH4 q11EdgeS004G006082P02AtanH3 q11EdgeS004G006082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ad05bc572e7cb7c : q11EdgeS004G006082P02AtanH2 = N3.frac (1215116477585783600824715180162511084062131358769940672638321401648491441213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanH2_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 2 4 = q11EdgeS004G006082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH2 = N3.frac (1215116477585783600824715180162511084062131358769940672638321401648491441213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ad05bc572e7cb7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P02AtanH3 = N3.frac (143491521057137977551002482599881790873304467747439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_757996147ddbc91d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12974339162423544283849 : Int) * (143491521057137977551002482599881790873304467747439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1861707661127347915301997570466289481262996352972653067990339169458812711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH3) = N3.frac (-1861707661127347915301997570466289481262996352972653067990339169458812711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1861707661127347915301997570466289481262996352972653067990339169458812711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215116477585783600824715180162511084062131358769940672638321401648491441213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH3)) = N3.frac (1215116477585783600824715180162511084062131358769940672638321401648491441213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215116477585783600824715180162511084062131358769940672638321401648491441213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215116477585783600824715180162511084062131358769940672638321401648491441213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH3)) = q11EdgeS004G006082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P02AtanDown ^ 2) 2 3 q11EdgeS004G006082P02AtanH3 q11EdgeS004G006082P02AtanH2 q11EdgeS004G006082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58fbbea5958c18b4 : q11EdgeS004G006082P02AtanH1 = N3.frac (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanH1_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 1 5 = q11EdgeS004G006082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH1 = N3.frac (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58fbbea5958c18b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P02AtanH2 = N3.frac (1215116477585783600824715180162511084062131358769940672638321401648491441213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ad05bc572e7cb7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12974339162423544283849 : Int) * (1215116477585783600824715180162511084062131358769940672638321401648491441213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15765333302047383024929667835153145558967714697813733481598775031091569051406346879005765968868837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH2) = N3.frac (-15765333302047383024929667835153145558967714697813733481598775031091569051406346879005765968868837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15765333302047383024929667835153145558967714697813733481598775031091569051406346879005765968868837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH2)) = N3.frac (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH2)) = q11EdgeS004G006082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P02AtanDown ^ 2) 1 4 q11EdgeS004G006082P02AtanH2 q11EdgeS004G006082P02AtanH1 q11EdgeS004G006082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_978f82255c8322b9 : q11EdgeS004G006082P02AtanH0 = N3.frac (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanH0_exact : hsum (-q11EdgeS004G006082P02AtanDown ^ 2) 0 6 = q11EdgeS004G006082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge8 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (-12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P02AtanH0 = N3.frac (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_978f82255c8322b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P02AtanH1 = N3.frac (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58fbbea5958c18b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12974339162423544283849 : Int) * (2451299693186603762141320402790679546807156008624120215807234282003572214225233488397515444442876443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31803993608147771737976659795473402421463726854240021419924811452539657176322065039443538982563184835889635815840027469107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH1) = N3.frac (-31803993608147771737976659795473402421463726854240021419924811452539657176322065039443538982563184835889635815840027469107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31803993608147771737976659795473402421463726854240021419924811452539657176322065039443538982563184835889635815840027469107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH1)) = N3.frac (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P02AtanDown ^ 2)) * q11EdgeS004G006082P02AtanH1)) = q11EdgeS004G006082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P02AtanDown ^ 2) 0 5 q11EdgeS004G006082P02AtanH1 q11EdgeS004G006082P02AtanH0 q11EdgeS004G006082P02AtanH1_exact hBridge33
theorem q11EdgeS004G006082P02AtanP0_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7b93e778de78704 : q11EdgeS004G006082P02AtanP1 = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanP1_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP1 = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7b93e778de78704
  have hBridge2 : q11EdgeS004G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge10 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12974339162423544283849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02AtanP0 * (q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12974339162423544283849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12974339162423544283849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P02AtanP0 * (q11EdgeS004G006082P02AtanDown ^ 2)) = q11EdgeS004G006082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02AtanDown ^ 2) 0 q11EdgeS004G006082P02AtanP0 q11EdgeS004G006082P02AtanP1 q11EdgeS004G006082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_966c73c3235bd1dc : q11EdgeS004G006082P02AtanP2 = N3.frac (168333476701597276621746039349457162282254801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanP2_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP2 = N3.frac (168333476701597276621746039349457162282254801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_966c73c3235bd1dc
  have hBridge2 : q11EdgeS004G006082P02AtanP1 = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7b93e778de78704
  have hBridge3 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge10 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12974339162423544283849 : Int) * (12974339162423544283849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (168333476701597276621746039349457162282254801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02AtanP1 * (q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (168333476701597276621746039349457162282254801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168333476701597276621746039349457162282254801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (168333476701597276621746039349457162282254801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P02AtanP1 * (q11EdgeS004G006082P02AtanDown ^ 2)) = q11EdgeS004G006082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02AtanDown ^ 2) 1 q11EdgeS004G006082P02AtanP1 q11EdgeS004G006082P02AtanP2 q11EdgeS004G006082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f6065da67a74113 : q11EdgeS004G006082P02AtanP3 = N3.frac (2184015619116444815863457044351221240336265769922558146090487009049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanP3_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP3 = N3.frac (2184015619116444815863457044351221240336265769922558146090487009049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f6065da67a74113
  have hBridge2 : q11EdgeS004G006082P02AtanP2 = N3.frac (168333476701597276621746039349457162282254801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_966c73c3235bd1dc
  have hBridge3 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge10 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168333476701597276621746039349457162282254801 : Int) * (12974339162423544283849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2184015619116444815863457044351221240336265769922558146090487009049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02AtanP2 * (q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (2184015619116444815863457044351221240336265769922558146090487009049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2184015619116444815863457044351221240336265769922558146090487009049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2184015619116444815863457044351221240336265769922558146090487009049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P02AtanP2 * (q11EdgeS004G006082P02AtanDown ^ 2)) = q11EdgeS004G006082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02AtanDown ^ 2) 2 q11EdgeS004G006082P02AtanP2 q11EdgeS004G006082P02AtanP3 q11EdgeS004G006082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8fba2afe3fe4f5d8 : q11EdgeS004G006082P02AtanP4 = N3.frac (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanP4_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP4 = N3.frac (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fba2afe3fe4f5d8
  have hBridge2 : q11EdgeS004G006082P02AtanP3 = N3.frac (2184015619116444815863457044351221240336265769922558146090487009049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f6065da67a74113
  have hBridge3 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge10 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2184015619116444815863457044351221240336265769922558146090487009049 : Int) * (12974339162423544283849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02AtanP3 * (q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P02AtanP3 * (q11EdgeS004G006082P02AtanDown ^ 2)) = q11EdgeS004G006082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02AtanDown ^ 2) 3 q11EdgeS004G006082P02AtanP3 q11EdgeS004G006082P02AtanP4 q11EdgeS004G006082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6d9f67c2c8f36de : q11EdgeS004G006082P02AtanP5 = N3.frac (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanP5_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP5 = N3.frac (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6d9f67c2c8f36de
  have hBridge2 : q11EdgeS004G006082P02AtanP4 = N3.frac (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fba2afe3fe4f5d8
  have hBridge3 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge10 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28336159378447193143982834548904637209440139258613109059508705291332645516337296687549601 : Int) * (12974339162423544283849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02AtanP4 * (q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P02AtanP4 * (q11EdgeS004G006082P02AtanDown ^ 2)) = q11EdgeS004G006082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02AtanDown ^ 2) 4 q11EdgeS004G006082P02AtanP4 q11EdgeS004G006082P02AtanP5 q11EdgeS004G006082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3dc2cdb8da689677 : q11EdgeS004G006082P02AtanP6 = N3.frac (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanP6_exact : (q11EdgeS004G006082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P02AtanP6 = N3.frac (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3dc2cdb8da689677
  have hBridge2 : q11EdgeS004G006082P02AtanP5 = N3.frac (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6d9f67c2c8f36de
  have hBridge3 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113904956707 : Int) * (113904956707 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12974339162423544283849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P02AtanDown ^ 2) = (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanDown) := pow_two q11EdgeS004G006082P02AtanDown
  have hBridge10 : (q11EdgeS004G006082P02AtanDown ^ 2) = N3.frac (12974339162423544283849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367642942336462615087929936329452431152406464412025188281884902622826710398077381466539327226831197670210694249 : Int) * (12974339162423544283849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P02AtanP5 * (q11EdgeS004G006082P02AtanDown ^ 2)) = N3.frac (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P02AtanP5 * (q11EdgeS004G006082P02AtanDown ^ 2)) = q11EdgeS004G006082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P02AtanDown ^ 2) 5 q11EdgeS004G006082P02AtanP5 q11EdgeS004G006082P02AtanP6 q11EdgeS004G006082P02AtanP5_exact hBridge19
def q11EdgeS004G006082P02AtanSeries : QI := ⟨((15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773 : Rat) / (45045 * 2 ^ 520)), ((15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G006082P02AtanShifted : QI := ⟨((5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G006082P02AtanPositive : QI := ⟨((18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G006082P02AtanValue : QI := ⟨((672125928749 : Rat) / 549755813888), ((336062964375 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ca2453c91050f482 : q11EdgeS004G006082P02AtanSeries.lo = N3.frac (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b80a5f57af605e8 : q11EdgeS004G006082P02AtanSeries.hi = N3.frac (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanSeries_exact : atser q11EdgeS004G006082P02AtanRatio = q11EdgeS004G006082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P02AtanRatio q11EdgeS004G006082P02AtanDown q11EdgeS004G006082P02AtanUp q11EdgeS004G006082P02AtanH0 q11EdgeS004G006082P02AtanP6 q11EdgeS004G006082P02AtanSeries
    q11EdgeS004G006082P02AtanDown_exact q11EdgeS004G006082P02AtanUp_exact q11EdgeS004G006082P02AtanH0_exact q11EdgeS004G006082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P02AtanDown = N3.frac (113904956707) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P02AtanUp = N3.frac (28476239177) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G006082P02AtanH0 = N3.frac (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_978f82255c8322b9
  have hBridge7 : q11EdgeS004G006082P02AtanP6 = N3.frac (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3dc2cdb8da689677
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113904956707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113904956707 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (113904956707 : Int) * (8915691833962990491419783271194962742130966845299019450538309858960804353112032674352277610133114401089514855069730037078733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1015541492360507864165423068468785071298905783437837176983117112329881695851123222492865610449057820363179423198350979339630587115412231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanH0) = N3.frac (1015541492360507864165423068468785071298905783437837176983117112329881695851123222492865610449057820363179423198350979339630587115412231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113904956707 : Int) * (4769924224544587754208297707538760238563322079441655677798432100510497431678638220683316392091939449802660257980849225114633807884401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) = N3.frac (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) / (13 : Rat)) = N3.frac (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1015541492360507864165423068468785071298905783437837176983117112329881695851123222492865610449057820363179423198350979339630587115412231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanH0) - ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) / (13 : Rat))) = N3.frac (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1015541492360507864165423068468785071298905783437837176983117112329881695851123222492865610449057820363179423198350979339630587115412231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (543318012292421814934258507437369832498008193336899004712031149481127282554389976863648665598415800193437416378738082221776860999231251165627507 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15960286303061560946442640830342033451482466352487991239179787664091552600089548133741140283878463974553765364912810658777584562723905869649470605331215940614283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanH0) + ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) / (13 : Rat))) = N3.frac (15960286303061560946442640830342033451482466352487991239179787664091552600089548133741140283878463974553765364912810658777584562723905869649470605331215940614283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28476239177 : Int) * 1099511627776 - (113904956707 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G006082P02AtanUp - q11EdgeS004G006082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15960286303061560946442640830342033451482466352487991239179787664091552600089548133741140283878463974553765364912810658777584562723905869649470605331215940614283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanH0) + ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P02AtanUp - q11EdgeS004G006082P02AtanDown)) = N3.frac (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082P02AtanSeries.lo = N3.frac (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2453c91050f482
  have hBridge52 : q11EdgeS004G006082P02AtanSeries.hi = N3.frac (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b80a5f57af605e8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanH0) - ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) / (13 : Rat))) = q11EdgeS004G006082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanH0) + ((q11EdgeS004G006082P02AtanDown * q11EdgeS004G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P02AtanUp - q11EdgeS004G006082P02AtanDown)) = q11EdgeS004G006082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc7bdb0b534ca871 : q11EdgeS004G006082P02AtanShifted.lo = N3.frac (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8db4e3785ed0c0f7 : q11EdgeS004G006082P02AtanShifted.hi = N3.frac (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanShifted_exact : atanS q11EdgeS004G006082P02AtanReduced = q11EdgeS004G006082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P02AtanReduced q11EdgeS004G006082P02AtanRatio q11EdgeS004G006082P02AtanIndex q11EdgeS004G006082P02AtanSeries q11EdgeS004G006082P02AtanShifted
    q11EdgeS004G006082P02AtanIndex_exact q11EdgeS004G006082P02AtanRatio_exact q11EdgeS004G006082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P02AtanSeries.lo = N3.frac (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2453c91050f482
  have hBridge9 : q11EdgeS004G006082P02AtanSeries.hi = N3.frac (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b80a5f57af605e8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15960286303057795752617454347164539040025925379548780042399962953988898224223643921673038361338798889301168343417470137482079907814108956002745932760638141990773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082P02AtanSeries.lo) = N3.frac (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15960286303202180109891624700404617498698499528730436842516131289582003325335873003716276626236783162966260360753705062889948324052231323713944146142837781592203 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082P02AtanSeries.hi) = N3.frac (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P02AtanShifted.lo = N3.frac (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc7bdb0b534ca871
  have hBridge21 : q11EdgeS004G006082P02AtanShifted.hi = N3.frac (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8db4e3785ed0c0f7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082P02AtanSeries.lo) = q11EdgeS004G006082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082P02AtanSeries.hi) = q11EdgeS004G006082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef621094b40ab43e : q11EdgeS004G006082P02AtanPositive.lo = N3.frac (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99e27568d1112db0 : q11EdgeS004G006082P02AtanPositive.hi = N3.frac (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P02AtanPositive_exact : atanP q11EdgeS004G006082P02AtanMagnitude = q11EdgeS004G006082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P02AtanMagnitude q11EdgeS004G006082P02AtanReduced q11EdgeS004G006082P02AtanShifted q11EdgeS004G006082P02AtanPositive
    q11EdgeS004G006082P02AtanReduced_exact q11EdgeS004G006082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P02AtanMagnitude = N3.frac (2313072034895005221661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (2313072034895005221661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1473433327220005221660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P02AtanShifted.lo = N3.frac (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc7bdb0b534ca871
  have hBridge24 : q11EdgeS004G006082P02AtanShifted.hi = N3.frac (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8db4e3785ed0c0f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5134298959397937378875773894491263553694528885123305058949597202809862619893443862796166515179904468299088404534871969247642904880656674509464034956720638777963651543475504283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P02AtanShifted.hi) = N3.frac (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5134298959384167813523963900381093020201111729793002042517019111313580014409587405223014825879927004526033068884444137041220029611267367204940531335462201066060327692426722149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P02AtanShifted.lo) = N3.frac (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P02AtanPositive.lo = N3.frac (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef621094b40ab43e
  have hBridge46 : q11EdgeS004G006082P02AtanPositive.hi = N3.frac (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e27568d1112db0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P02AtanShifted.hi) = q11EdgeS004G006082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P02AtanShifted.lo) = q11EdgeS004G006082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P02AtanValue_exact : atanI q11EdgeS004G006082P02AtanArgument = q11EdgeS004G006082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P02AtanArgument q11EdgeS004G006082P02AtanMagnitude q11EdgeS004G006082P02AtanPositive q11EdgeS004G006082P02AtanValue
    q11EdgeS004G006082P02AtanMagnitude_exact q11EdgeS004G006082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P02AtanArgument = N3.frac (2313072034895005221661) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (2313072034895005221661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2313072034895005221661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P02AtanPositive.lo = N3.frac (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef621094b40ab43e
  have hBridge10 : q11EdgeS004G006082P02AtanPositive.hi = N3.frac (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e27568d1112db0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1344251857498 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1466847329637280517197497824089991591081159064920037343275717593351270288846538645805436812499350299170086838223195495445540156039716757503017168185148636872957197164899991552 rfl
  have hInt13 : (18027074019062559551097194733374134903234903928808621498938185123862754534291257789812439432519982883187588421462981125162586310579075420897639737021894305365521268188670507877 : Int) * 1099511627776 < ((1344251857498 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13278140663630890536276915165269928790078705031480948000951768374237764397058317886666253318382684976716082230429398844415478976071223995505701184341195555127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P02AtanPositive.lo) = N3.frac (1344251857498) 1099511627776 := root129_rdn_cert (1344251857498 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1344251857500 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1861656631167154945740973218507778279232220638740068613925316529441087266446868138655038282253932855427772733796889353027752292104466936942690553644888410013317128443444330495 rfl
  have hInt17 : (18027074019076329116522729667450646291995693149085724117276562535841042066496251677223536295249484629623002207767819133748440031191727699901468336303707446842468183802351010971 : Int) * 1099511627776 ≤ (1344251857500 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12883331362101016107733439770852142101927643457660916730302169438147947419457988393816651848628102420458396334855704986833266840006473816066027798881455781986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G006082P02AtanPositive.hi) = N3.frac (1344251857500) 1099511627776 := root129_rup_cert (1344251857500 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P02AtanValue.lo = N3.frac (672125928749) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G006082P02AtanValue.hi = N3.frac (336062964375) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1344251857498 : Int) * 549755813888 = (672125928749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P02AtanPositive.lo) = q11EdgeS004G006082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1344251857500 : Int) * 274877906944 = (336062964375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P02AtanPositive.hi) = q11EdgeS004G006082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P02 : EV := ⟨⟨((72281737585 : Rat) / 1099511627776), ((72281737589 : Rat) / 1099511627776)⟩, ⟨((653974298989 : Rat) / 1099511627776), ((326987149495 : Rat) / 549755813888)⟩, ⟨((672125928749 : Rat) / 549755813888), ((336062964375 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G006082P02AtU_exact : edge q11EdgeS004G006082P02U q11EdgeS004G006082Y = q11EdgeS004G006082P02 := by
  refine q11Edge082_exact q11EdgeS004G006082P02U q11EdgeS004G006082Y q11EdgeS004G006082P02LogArgument q11EdgeS004G006082P02AtanArgument q11EdgeS004G006082P02LogValue q11EdgeS004G006082P02AtanValue q11EdgeS004G006082P02
    q11EdgeS004G006082P02LogArgument_exact q11EdgeS004G006082P02AtanArgument_exact q11EdgeS004G006082P02LogValue_exact q11EdgeS004G006082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P02U = N3.frac (2313072034895005221661) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (2313072034895005221661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2313072034895005221661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P02LogValue.lo = N3.frac (653974298989) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G006082P02LogValue.hi = N3.frac (326987149495) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (653974298989 : Int) * (1099511627776 : Int) = (653974298989 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) = N3.frac (653974298989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (326987149495 : Int) * (549755813888 : Int) = (326987149495 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) = N3.frac (326987149495) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P02AtanValue.lo = N3.frac (672125928749) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G006082P02AtanValue.hi = N3.frac (336062964375) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((653974298989 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-445537328787 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) - (1 : Rat)) = N3.frac (-445537328787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2313072034895005221661 : Int) * (-445537328787 : Int) * (1492640243332205683604266680320000 : Int) = (-1030559935719031078467258771255207 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1030559935719031078467258771255207) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (672125928749 : Int) * (2332250380206571380631666688 : Int) = (1763571706905217154526796875 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.lo) = N3.frac (1763571706905217154526796875) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1030559935719031078467258771255207 : Int) * 2332250380206571380631666688 + (1763571706905217154526796875 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (98125956700307900429891228744793 : Int) * 1492640243332205683604266680320000 * 2332250380206571380631666688 := rfl
  have hBridge57 : ((q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.lo)) = N3.frac (98125956700307900429891228744793) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((326987149495 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-222768664393 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) - (1 : Rat)) = N3.frac (-222768664393) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7694021872846421049506529280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2313072034895005221661 : Int) * (-222768664393 : Int) * (7694021872846421049506529280000 : Int) = (-5312164617096484569238988484709 : Int) * 1357548392963695445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5312164617096484569238988484709) (7694021872846421049506529280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (336062964375 : Int) * (1166125190103285690315833344 : Int) = (881785853453920512744140625 : Int) * 271509678592739089 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.hi) = N3.frac (881785853453920512744140625) (1166125190103285690315833344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7694021872846421049506529280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1166125190103285690315833344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (746320121666102841802133340160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5312164617096484569238988484709 : Int) * 1166125190103285690315833344 + (881785853453920512744140625 : Int) * 7694021872846421049506529280000) * (746320121666102841802133340160000 : Int) = (49062978352150124940068116983227 : Int) * 7694021872846421049506529280000 * 1166125190103285690315833344 := rfl
  have hBridge77 : ((q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.hi)) = N3.frac (49062978352150124940068116983227) (746320121666102841802133340160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (72281737585 : Int) * 1492640243332205683604266680320000 ≤ (98125956700307900429891228744793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1283796200533493910562788886970368 rfl
  have hInt80 : (98125956700307900429891228744793 : Int) * 1099511627776 < ((72281737585 : Int)+1) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208844042798711773041477793349631 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.lo))) = N3.frac (72281737585) 1099511627776 := root129_rdn_cert (72281737585 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (746320121666102841802133340160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((72281737589 : Int)-1) * 746320121666102841802133340160000 < (49062978352150124940068116983227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597755056613190636516047325233151 rfl
  have hInt84 : (49062978352150124940068116983227 : Int) * 1099511627776 ≤ (72281737589 : Int) * 746320121666102841802133340160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148565065052912205286086014926848 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.hi))) = N3.frac (72281737589) 1099511627776 := root129_rup_cert (72281737589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P02.g.lo = N3.frac (72281737585) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (72281737585 : Int) * 1099511627776 = (72281737585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.lo))) = q11EdgeS004G006082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P02.g.hi = N3.frac (72281737589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (72281737589 : Int) * 1099511627776 = (72281737589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P02AtanValue.hi))) = q11EdgeS004G006082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P02.l.lo = N3.frac (653974298989) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (653974298989 : Int) * 1099511627776 = (653974298989 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.lo) = q11EdgeS004G006082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P02.l.hi = N3.frac (326987149495) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (326987149495 : Int) * 549755813888 = (326987149495 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P02LogValue.hi) = q11EdgeS004G006082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P02.a.lo = N3.frac (672125928749) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (672125928749 : Int) * 549755813888 = (672125928749 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G006082P02AtanValue.lo = q11EdgeS004G006082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P02.a.hi = N3.frac (336062964375) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (336062964375 : Int) * 274877906944 = (336062964375 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G006082P02AtanValue.hi = q11EdgeS004G006082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P02_exact : edge (q11EdgeS004G006082X - pinnedEdge 2) q11EdgeS004G006082Y = q11EdgeS004G006082P02 := by
  rw [q11EdgeS004G006082P02U_exact]
  exact q11EdgeS004G006082P02AtU_exact

end Li2Lean.P0.Q11Data
end
