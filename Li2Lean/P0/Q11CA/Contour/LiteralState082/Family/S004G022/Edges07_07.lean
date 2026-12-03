/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P07U : Rat := ((671132165432334090643 : Rat) / 726743126229349050625)
def q11EdgeS004G022082P07LogArgument : Rat := ((783887838639974701439099992622109740153449 : Rat) / 528155571521607568045290494522588812890625)
def q11EdgeS004G022082P07AtanArgument : Rat := ((671132165432334090643 : Rat) / 577468142118750000000)
theorem q11EdgeS004G022082P07U_exact : q11EdgeS004G022082X - pinnedEdge 7 = q11EdgeS004G022082P07U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (36 : Int) * 5813945009834792405000) * (726743126229349050625 : Int) = (671132165432334090643 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 7) = N3.frac (671132165432334090643) (726743126229349050625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P07U = N3.frac (671132165432334090643) (726743126229349050625) := rfl
  have hInt9 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (671132165432334090643 : Int) * 726743126229349050625 = (671132165432334090643 : Int) * 726743126229349050625 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 7) = q11EdgeS004G022082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P07LogArgument_exact : q11EdgeS004G022082P07U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P07LogArgument := by
  have hBridge1 : q11EdgeS004G022082P07U = N3.frac (671132165432334090643) (726743126229349050625) := rfl
  have hInt2 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (671132165432334090643 : Int) * (671132165432334090643 : Int) * (528155571521607568045290494522588812890625 : Int) = (450418383477893853699998430122109740153449 : Int) * 726743126229349050625 * 726743126229349050625 := rfl
  have hBridge6 : (q11EdgeS004G022082P07U * q11EdgeS004G022082P07U) = N3.frac (450418383477893853699998430122109740153449) (528155571521607568045290494522588812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07U ^ 2) = (q11EdgeS004G022082P07U * q11EdgeS004G022082P07U) := pow_two q11EdgeS004G022082P07U
  have hBridge8 : (q11EdgeS004G022082P07U ^ 2) = N3.frac (450418383477893853699998430122109740153449) (528155571521607568045290494522588812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((450418383477893853699998430122109740153449 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 528155571521607568045290494522588812890625) * (528155571521607568045290494522588812890625 : Int) = (783887838639974701439099992622109740153449 : Int) * 528155571521607568045290494522588812890625 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P07U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (783887838639974701439099992622109740153449) (528155571521607568045290494522588812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P07LogArgument = N3.frac (783887838639974701439099992622109740153449) (528155571521607568045290494522588812890625) := rfl
  have hInt23 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (783887838639974701439099992622109740153449 : Int) * 528155571521607568045290494522588812890625 = (783887838639974701439099992622109740153449 : Int) * 528155571521607568045290494522588812890625 := rfl
  have hBridge26 : ((q11EdgeS004G022082P07U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P07AtanArgument_exact : q11EdgeS004G022082P07U / q11EdgeS004G022082Y = q11EdgeS004G022082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P07U = N3.frac (671132165432334090643) (726743126229349050625) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577468142118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (671132165432334090643 : Int) * 1162789001966958481 * (577468142118750000000 : Int) = (671132165432334090643 : Int) * 726743126229349050625 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P07U / q11EdgeS004G022082Y) = N3.frac (671132165432334090643) (577468142118750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P07AtanArgument = N3.frac (671132165432334090643) (577468142118750000000) := rfl
  have hInt10 : (577468142118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (577468142118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (671132165432334090643 : Int) * 577468142118750000000 = (671132165432334090643 : Int) * 577468142118750000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P07U / q11EdgeS004G022082Y) = q11EdgeS004G022082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P07LogK : Int := 1
def q11EdgeS004G022082P07LogDown : Rat := ((407973445671 : Rat) / 549755813888)
def q11EdgeS004G022082P07LogUp : Rat := ((815946891343 : Rat) / 1099511627776)
def q11EdgeS004G022082P07LogY : Rat := ((-141782368217 : Rat) / 957729259559)
theorem q11EdgeS004G022082P07LogK_exact : logRed q11EdgeS004G022082P07LogArgument = q11EdgeS004G022082P07LogK := by
  have hBridge1 : q11EdgeS004G022082P07LogArgument = N3.frac (783887838639974701439099992622109740153449) (528155571521607568045290494522588812890625) := rfl
  have hInt2 : (528155571521607568045290494522588812890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (56763159831514516816620166682861232912799 : Int) * 783887838639974701439099992622109740153449 + (-84247810823067223506288914067100371557430 : Int) * 528155571521607568045290494522588812890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P07LogArgument.num = (783887838639974701439099992622109740153449 : Int) ∧ q11EdgeS004G022082P07LogArgument.den = (528155571521607568045290494522588812890625 : Nat) := N3.canonical hInt2 (56763159831514516816620166682861232912799) (-84247810823067223506288914067100371557430) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 783887838639974701439099992622109740153449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (783887838639974701439099992622109740153449 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 783887838639974701439099992622109740153449 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 528155571521607568045290494522588812890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (528155571521607568045290494522588812890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 528155571521607568045290494522588812890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1056311143043215136090580989045177625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (783887838639974701439099992622109740153449 : Int) * 1 * (1056311143043215136090580989045177625781250 : Int) = (783887838639974701439099992622109740153449 : Int) * 528155571521607568045290494522588812890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P07LogArgument / pow2z (1 : Int)) = N3.frac (783887838639974701439099992622109740153449) (1056311143043215136090580989045177625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1056311143043215136090580989045177625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056311143043215136090580989045177625781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (783887838639974701439099992622109740153449 : Int) * 3 ≤ (4 : Int) * 1056311143043215136090580989045177625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1873581056252936440045023978314381282664653 rfl
  have hBridge42 : (q11EdgeS004G022082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1056311143043215136090580989045177625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056311143043215136090580989045177625781249 rfl
  have hInt45 : (2 : Int) * 1056311143043215136090580989045177625781250 ≤ (783887838639974701439099992622109740153449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239041229833493832136137999775973968897847 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 783887838639974701439099992622109740153449 : Int) - (Nat.log2 528155571521607568045290494522588812890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G022082P07LogDown_exact : rdn (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK) = q11EdgeS004G022082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogArgument = N3.frac (783887838639974701439099992622109740153449) (528155571521607568045290494522588812890625) := rfl
  have hInt10 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1056311143043215136090580989045177625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783887838639974701439099992622109740153449 : Int) * 1 * (1056311143043215136090580989045177625781250 : Int) = (783887838639974701439099992622109740153449 : Int) * 528155571521607568045290494522588812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK) = N3.frac (783887838639974701439099992622109740153449) (1056311143043215136090580989045177625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1056311143043215136090580989045177625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815946891342 : Int) * 1056311143043215136090580989045177625781250 ≤ (783887838639974701439099992622109740153449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822934144733413682269030290999966399661924 rfl
  have hInt18 : (783887838639974701439099992622109740153449 : Int) * 1099511627776 < ((815946891342 : Int)+1) * 1056311143043215136090580989045177625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233376998309801453821550698045211226119325 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK)) = N3.frac (815946891342) 1099511627776 := root129_rdn_cert (815946891342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P07LogDown = N3.frac (407973445671) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815946891342 : Int) * 549755813888 = (407973445671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK)) = q11EdgeS004G022082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P07LogUp_exact : rup (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK) = q11EdgeS004G022082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogArgument = N3.frac (783887838639974701439099992622109740153449) (528155571521607568045290494522588812890625) := rfl
  have hInt10 : (528155571521607568045290494522588812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1056311143043215136090580989045177625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783887838639974701439099992622109740153449 : Int) * 1 * (1056311143043215136090580989045177625781250 : Int) = (783887838639974701439099992622109740153449 : Int) * 528155571521607568045290494522588812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK) = N3.frac (783887838639974701439099992622109740153449) (1056311143043215136090580989045177625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1056311143043215136090580989045177625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815946891343 : Int)-1) * 1056311143043215136090580989045177625781250 < (783887838639974701439099992622109740153449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822934144733413682269030290999966399661923 rfl
  have hInt18 : (783887838639974701439099992622109740153449 : Int) * 1099511627776 ≤ (815946891343 : Int) * 1056311143043215136090580989045177625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233376998309801453821550698045211226119326 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK)) = N3.frac (815946891343) 1099511627776 := root129_rup_cert (815946891343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P07LogUp = N3.frac (815946891343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815946891343 : Int) * 1099511627776 = (815946891343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P07LogArgument / pow2z q11EdgeS004G022082P07LogK)) = q11EdgeS004G022082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P07LogY_exact : logCoordinate q11EdgeS004G022082P07LogDown = q11EdgeS004G022082P07LogY := by
  have hBridge1 : q11EdgeS004G022082P07LogDown = N3.frac (407973445671) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407973445671 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141782368217 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P07LogDown - (1 : Rat)) = N3.frac (-141782368217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407973445671 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957729259559 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P07LogDown + (1 : Rat)) = N3.frac (957729259559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141782368217 : Int) * 549755813888 * (957729259559 : Int) = (-141782368217 : Int) * 549755813888 * (957729259559 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P07LogDown - (1 : Rat)) / (q11EdgeS004G022082P07LogDown + (1 : Rat))) = N3.frac (-141782368217) (957729259559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P07LogDown = ((q11EdgeS004G022082P07LogDown - (1 : Rat)) / (q11EdgeS004G022082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P07LogDown = N3.frac (-141782368217) (957729259559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt23 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141782368217 : Int) * 957729259559 = (-141782368217 : Int) * 957729259559 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P07LogDown = q11EdgeS004G022082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P07LogH0 : Rat := ((323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044 : Rat) / 321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495)
def q11EdgeS004G022082P07LogH1 : Rat := ((118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141 : Rat) / 350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895)
def q11EdgeS004G022082P07LogH2 : Rat := ((77616441592231088359145875647490532806688405561006731764451244552175892384 : Rat) / 381998566685939782925941010252259696993744277755032085033163391360194187295)
def q11EdgeS004G022082P07LogH3 : Rat := ((84737798493110276676247954216725991142355278743055 : Rat) / 583047929684524598155020615213643601574349966417173)
def q11EdgeS004G022082P07LogH4 : Rat := ((10270618840204723067451092 : Rat) / 90807288126927608894573619)
def q11EdgeS004G022082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P07LogP1 : Rat := ((20102239937220971759089 : Rat) / 917245334615430392874481)
def q11EdgeS004G022082P07LogP2 : Rat := ((404100050493601818610064905593100887054109921 : Rat) / 841339003873772868910563658316946034017821019361)
def q11EdgeS004G022082P07LogP3 : Rat := ((8123316173665493740044601491973562862558626951788707953370536821969 : Rat) / 771714276133211682678668707580322620189382379303095121279117962343826641)
def q11EdgeS004G022082P07LogP4 : Rat := ((163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241 : Rat) / 707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321)
def q11EdgeS004G022082P07LogP5 : Rat := ((3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449 : Rat) / 649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401)
def q11EdgeS004G022082P07LogP6 : Rat := ((65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961 : Rat) / 595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881)
theorem q11EdgeS004G022082P07LogH6_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 6 0 = q11EdgeS004G022082P07LogH6 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P07LogH5_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 5 1 = q11EdgeS004G022082P07LogH5 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20102239937220971759089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 917245334615430392874481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH6)) = q11EdgeS004G022082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 5 0 q11EdgeS004G022082P07LogH6 q11EdgeS004G022082P07LogH5 q11EdgeS004G022082P07LogH6_exact hBridge32
theorem q11EdgeS004G022082P07LogH4_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 4 2 = q11EdgeS004G022082P07LogH4 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH4 = N3.frac (10270618840204723067451092) (90807288126927608894573619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10089698680769734321619291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20102239937220971759089 : Int) * (1 : Int) * (10089698680769734321619291 : Int) = (20102239937220971759089 : Int) * 917245334615430392874481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH5) = N3.frac (20102239937220971759089) (10089698680769734321619291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10089698680769734321619291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90807288126927608894573619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10089698680769734321619291 + (20102239937220971759089 : Int) * 9) * (90807288126927608894573619 : Int) = (10270618840204723067451092 : Int) * 9 * 10089698680769734321619291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH5)) = N3.frac (10270618840204723067451092) (90807288126927608894573619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90807288126927608894573619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90807288126927608894573619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10270618840204723067451092 : Int) * 90807288126927608894573619 = (10270618840204723067451092 : Int) * 90807288126927608894573619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH5)) = q11EdgeS004G022082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 4 1 q11EdgeS004G022082P07LogH5 q11EdgeS004G022082P07LogH4 q11EdgeS004G022082P07LogH5_exact hBridge32
theorem q11EdgeS004G022082P07LogH3_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 3 3 = q11EdgeS004G022082P07LogH3 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH3 = N3.frac (84737798493110276676247954216725991142355278743055) (583047929684524598155020615213643601574349966417173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P07LogH4 = N3.frac (10270618840204723067451092) (90807288126927608894573619) := rfl
  have hInt19 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90807288126927608894573619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83292561383503514022145802173377657367764280916739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20102239937220971759089 : Int) * (10270618840204723067451092 : Int) * (83292561383503514022145802173377657367764280916739 : Int) = (206462444229537522014593149049761967798713975188 : Int) * 917245334615430392874481 * 90807288126927608894573619 := rfl
  have hBridge23 : ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH4) = N3.frac (206462444229537522014593149049761967798713975188) (83292561383503514022145802173377657367764280916739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83292561383503514022145802173377657367764280916739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (583047929684524598155020615213643601574349966417173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83292561383503514022145802173377657367764280916739 + (206462444229537522014593149049761967798713975188 : Int) * 7) * (583047929684524598155020615213643601574349966417173 : Int) = (84737798493110276676247954216725991142355278743055 : Int) * 7 * 83292561383503514022145802173377657367764280916739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH4)) = N3.frac (84737798493110276676247954216725991142355278743055) (583047929684524598155020615213643601574349966417173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (583047929684524598155020615213643601574349966417173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (583047929684524598155020615213643601574349966417173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84737798493110276676247954216725991142355278743055 : Int) * 583047929684524598155020615213643601574349966417173 = (84737798493110276676247954216725991142355278743055 : Int) * 583047929684524598155020615213643601574349966417173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH4)) = q11EdgeS004G022082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 3 2 q11EdgeS004G022082P07LogH4 q11EdgeS004G022082P07LogH3 q11EdgeS004G022082P07LogH4_exact hBridge32
theorem q11EdgeS004G022082P07LogH2_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 2 4 = q11EdgeS004G022082P07LogH2 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH2 = N3.frac (77616441592231088359145875647490532806688405561006731764451244552175892384) (381998566685939782925941010252259696993744277755032085033163391360194187295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P07LogH3 = N3.frac (84737798493110276676247954216725991142355278743055) (583047929684524598155020615213643601574349966417173) := rfl
  have hInt19 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (583047929684524598155020615213643601574349966417173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76399713337187956585188202050451939398748855551006417006632678272038837459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20102239937220971759089 : Int) * (84737798493110276676247954216725991142355278743055 : Int) * (76399713337187956585188202050451939398748855551006417006632678272038837459 : Int) = (243345651008626354791534719407718681587910002000062951563713256027410985 : Int) * 917245334615430392874481 * 583047929684524598155020615213643601574349966417173 := rfl
  have hBridge23 : ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH3) = N3.frac (243345651008626354791534719407718681587910002000062951563713256027410985) (76399713337187956585188202050451939398748855551006417006632678272038837459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76399713337187956585188202050451939398748855551006417006632678272038837459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381998566685939782925941010252259696993744277755032085033163391360194187295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76399713337187956585188202050451939398748855551006417006632678272038837459 + (243345651008626354791534719407718681587910002000062951563713256027410985 : Int) * 5) * (381998566685939782925941010252259696993744277755032085033163391360194187295 : Int) = (77616441592231088359145875647490532806688405561006731764451244552175892384 : Int) * 5 * 76399713337187956585188202050451939398748855551006417006632678272038837459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH3)) = N3.frac (77616441592231088359145875647490532806688405561006731764451244552175892384) (381998566685939782925941010252259696993744277755032085033163391360194187295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381998566685939782925941010252259696993744277755032085033163391360194187295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381998566685939782925941010252259696993744277755032085033163391360194187295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77616441592231088359145875647490532806688405561006731764451244552175892384 : Int) * 381998566685939782925941010252259696993744277755032085033163391360194187295 = (77616441592231088359145875647490532806688405561006731764451244552175892384 : Int) * 381998566685939782925941010252259696993744277755032085033163391360194187295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH3)) = q11EdgeS004G022082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 2 3 q11EdgeS004G022082P07LogH3 q11EdgeS004G022082P07LogH2 q11EdgeS004G022082P07LogH3_exact hBridge32
theorem q11EdgeS004G022082P07LogH1_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 1 5 = q11EdgeS004G022082P07LogH1 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH1 = N3.frac (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141) (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P07LogH2 = N3.frac (77616441592231088359145875647490532806688405561006731764451244552175892384) (381998566685939782925941010252259696993744277755032085033163391360194187295) := rfl
  have hInt19 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381998566685939782925941010252259696993744277755032085033163391360194187295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20102239937220971759089 : Int) * (77616441592231088359145875647490532806688405561006731764451244552175892384 : Int) * (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) = (1560264331960326694979061948280733377159405596886090214562714592549865468435728574790630837878176 : Int) * 917245334615430392874481 * 381998566685939782925941010252259696993744277755032085033163391360194187295 := rfl
  have hBridge23 : ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH2) = N3.frac (1560264331960326694979061948280733377159405596886090214562714592549865468435728574790630837878176) (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 + (1560264331960326694979061948280733377159405596886090214562714592549865468435728574790630837878176 : Int) * 3) * (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) = (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141 : Int) * 3 * 350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH2)) = N3.frac (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141) (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141 : Int) * 350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 = (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141 : Int) * 350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH2)) = q11EdgeS004G022082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 1 4 q11EdgeS004G022082P07LogH2 q11EdgeS004G022082P07LogH1 q11EdgeS004G022082P07LogH2_exact hBridge32
theorem q11EdgeS004G022082P07LogH0_exact : hsum (q11EdgeS004G022082P07LogY ^ 2) 0 6 = q11EdgeS004G022082P07LogH0 := by
  have hBridge1 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt2 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge6 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge8 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P07LogH0 = N3.frac (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044) (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P07LogH1 = N3.frac (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141) (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895) := rfl
  have hInt19 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20102239937220971759089 : Int) * (118355732039446872450581998382189220125509335847909673384657088527479639910769164925836378417851141 : Int) * (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) = (2379215323402392653072857399715678046702247227646182433586084375938632860763613400307002642727453705094799758306115770549 : Int) * 917245334615430392874481 * 350386403122459637266808809301725460245049790753070749510283121804789323327000309053137242739918895 := rfl
  have hBridge23 : ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH1) = N3.frac (2379215323402392653072857399715678046702247227646182433586084375938632860763613400307002642727453705094799758306115770549) (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 + (2379215323402392653072857399715678046702247227646182433586084375938632860763613400307002642727453705094799758306115770549 : Int) * 1) * (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) = (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044 : Int) * 1 * 321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH1)) = N3.frac (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044) (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044 : Int) * 321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 = (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044 : Int) * 321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P07LogY ^ 2) * q11EdgeS004G022082P07LogH1)) = q11EdgeS004G022082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 0 5 q11EdgeS004G022082P07LogH1 q11EdgeS004G022082P07LogH0 q11EdgeS004G022082P07LogH1_exact hBridge32
theorem q11EdgeS004G022082P07LogP0_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P07LogP0 := by
  have hBridge1 : q11EdgeS004G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P07LogP1_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P07LogP1 := by
  have hBridge1 : q11EdgeS004G022082P07LogP1 = N3.frac (20102239937220971759089) (917245334615430392874481) := rfl
  have hBridge2 : q11EdgeS004G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt4 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge8 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge10 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20102239937220971759089 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 1 * 917245334615430392874481 := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogP0 * (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20102239937220971759089 : Int) * 917245334615430392874481 = (20102239937220971759089 : Int) * 917245334615430392874481 := rfl
  have hBridge19 : (q11EdgeS004G022082P07LogP0 * (q11EdgeS004G022082P07LogY ^ 2)) = q11EdgeS004G022082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 0 q11EdgeS004G022082P07LogP0 q11EdgeS004G022082P07LogP1 q11EdgeS004G022082P07LogP0_exact hBridge19
theorem q11EdgeS004G022082P07LogP2_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P07LogP2 := by
  have hBridge1 : q11EdgeS004G022082P07LogP2 = N3.frac (404100050493601818610064905593100887054109921) (841339003873772868910563658316946034017821019361) := rfl
  have hBridge2 : q11EdgeS004G022082P07LogP1 = N3.frac (20102239937220971759089) (917245334615430392874481) := rfl
  have hBridge3 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt4 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge8 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge10 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge9.trans hBridge8
  have hInt11 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841339003873772868910563658316946034017821019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20102239937220971759089 : Int) * (20102239937220971759089 : Int) * (841339003873772868910563658316946034017821019361 : Int) = (404100050493601818610064905593100887054109921 : Int) * 917245334615430392874481 * 917245334615430392874481 := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogP1 * (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (404100050493601818610064905593100887054109921) (841339003873772868910563658316946034017821019361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841339003873772868910563658316946034017821019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841339003873772868910563658316946034017821019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404100050493601818610064905593100887054109921 : Int) * 841339003873772868910563658316946034017821019361 = (404100050493601818610064905593100887054109921 : Int) * 841339003873772868910563658316946034017821019361 := rfl
  have hBridge19 : (q11EdgeS004G022082P07LogP1 * (q11EdgeS004G022082P07LogY ^ 2)) = q11EdgeS004G022082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 1 q11EdgeS004G022082P07LogP1 q11EdgeS004G022082P07LogP2 q11EdgeS004G022082P07LogP1_exact hBridge19
theorem q11EdgeS004G022082P07LogP3_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P07LogP3 := by
  have hBridge1 : q11EdgeS004G022082P07LogP3 = N3.frac (8123316173665493740044601491973562862558626951788707953370536821969) (771714276133211682678668707580322620189382379303095121279117962343826641) := rfl
  have hBridge2 : q11EdgeS004G022082P07LogP2 = N3.frac (404100050493601818610064905593100887054109921) (841339003873772868910563658316946034017821019361) := rfl
  have hBridge3 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt4 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge8 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge10 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge9.trans hBridge8
  have hInt11 : (841339003873772868910563658316946034017821019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771714276133211682678668707580322620189382379303095121279117962343826641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404100050493601818610064905593100887054109921 : Int) * (20102239937220971759089 : Int) * (771714276133211682678668707580322620189382379303095121279117962343826641 : Int) = (8123316173665493740044601491973562862558626951788707953370536821969 : Int) * 841339003873772868910563658316946034017821019361 * 917245334615430392874481 := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogP2 * (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (8123316173665493740044601491973562862558626951788707953370536821969) (771714276133211682678668707580322620189382379303095121279117962343826641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771714276133211682678668707580322620189382379303095121279117962343826641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771714276133211682678668707580322620189382379303095121279117962343826641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8123316173665493740044601491973562862558626951788707953370536821969 : Int) * 771714276133211682678668707580322620189382379303095121279117962343826641 = (8123316173665493740044601491973562862558626951788707953370536821969 : Int) * 771714276133211682678668707580322620189382379303095121279117962343826641 := rfl
  have hBridge19 : (q11EdgeS004G022082P07LogP2 * (q11EdgeS004G022082P07LogY ^ 2)) = q11EdgeS004G022082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 2 q11EdgeS004G022082P07LogP2 q11EdgeS004G022082P07LogP3 q11EdgeS004G022082P07LogP2_exact hBridge19
theorem q11EdgeS004G022082P07LogP4_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P07LogP4 := by
  have hBridge1 : q11EdgeS004G022082P07LogP4 = N3.frac (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241) (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321) := rfl
  have hBridge2 : q11EdgeS004G022082P07LogP3 = N3.frac (8123316173665493740044601491973562862558626951788707953370536821969) (771714276133211682678668707580322620189382379303095121279117962343826641) := rfl
  have hBridge3 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt4 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge8 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge10 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge9.trans hBridge8
  have hInt11 : (771714276133211682678668707580322620189382379303095121279117962343826641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8123316173665493740044601491973562862558626951788707953370536821969 : Int) * (20102239937220971759089 : Int) * (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 : Int) = (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241 : Int) * 771714276133211682678668707580322620189382379303095121279117962343826641 * 917245334615430392874481 := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogP3 * (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241) (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241 : Int) * 707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 = (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241 : Int) * 707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 := rfl
  have hBridge19 : (q11EdgeS004G022082P07LogP3 * (q11EdgeS004G022082P07LogY ^ 2)) = q11EdgeS004G022082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 3 q11EdgeS004G022082P07LogP3 q11EdgeS004G022082P07LogP4 q11EdgeS004G022082P07LogP3_exact hBridge19
theorem q11EdgeS004G022082P07LogP5_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P07LogP5 := by
  have hBridge1 : q11EdgeS004G022082P07LogP5 = N3.frac (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449) (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401) := rfl
  have hBridge2 : q11EdgeS004G022082P07LogP4 = N3.frac (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241) (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321) := rfl
  have hBridge3 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt4 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge8 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge10 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge9.trans hBridge8
  have hInt11 : (707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163296850808931539404479073041998113596905464814153840738804015853217063284127737550626241 : Int) * (20102239937220971759089 : Int) * (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 : Int) = (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449 : Int) * 707851319439312398518805675357021131808181395460748988909662872332907723892929917279065136848321 * 917245334615430392874481 := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogP4 * (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449) (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449 : Int) * 649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 = (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449 : Int) * 649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 := rfl
  have hBridge19 : (q11EdgeS004G022082P07LogP4 * (q11EdgeS004G022082P07LogY ^ 2)) = q11EdgeS004G022082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 4 q11EdgeS004G022082P07LogP4 q11EdgeS004G022082P07LogP5 q11EdgeS004G022082P07LogP4_exact hBridge19
theorem q11EdgeS004G022082P07LogP6_exact : (q11EdgeS004G022082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P07LogP6 := by
  have hBridge1 : q11EdgeS004G022082P07LogP6 = N3.frac (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961) (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881) := rfl
  have hBridge2 : q11EdgeS004G022082P07LogP5 = N3.frac (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449) (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401) := rfl
  have hBridge3 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hInt4 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge8 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge10 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge9.trans hBridge8
  have hInt11 : (649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3282632475953718340092552013680375017682154195937559469788344441753640254245151801693297722769926417667333654449 : Int) * (20102239937220971759089 : Int) * (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 : Int) = (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961 : Int) * 649273320357086009328978796279444559016373328904856731602872062902586015071748535489035576973389780540423997508088596401 * 917245334615430392874481 := rfl
  have hBridge15 : (q11EdgeS004G022082P07LogP5 * (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961) (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961 : Int) * 595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 = (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961 : Int) * 595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 := rfl
  have hBridge19 : (q11EdgeS004G022082P07LogP5 * (q11EdgeS004G022082P07LogY ^ 2)) = q11EdgeS004G022082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07LogY ^ 2) 5 q11EdgeS004G022082P07LogP5 q11EdgeS004G022082P07LogP6 q11EdgeS004G022082P07LogP5_exact hBridge19
def q11EdgeS004G022082P07LogPositive : QI := ⟨((434169724149 : Rat) / 1099511627776), ((434169724225 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P07LogPositive_exact : logPos q11EdgeS004G022082P07LogArgument q11EdgeS004G022082P07LogK = q11EdgeS004G022082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P07LogArgument q11EdgeS004G022082P07LogK q11EdgeS004G022082P07LogDown q11EdgeS004G022082P07LogUp q11EdgeS004G022082P07LogY q11EdgeS004G022082P07LogH0 q11EdgeS004G022082P07LogP6 q11EdgeS004G022082P07LogPositive
    q11EdgeS004G022082P07LogDown_exact q11EdgeS004G022082P07LogUp_exact q11EdgeS004G022082P07LogY_exact q11EdgeS004G022082P07LogH0_exact q11EdgeS004G022082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P07LogDown = N3.frac (407973445671) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082P07LogUp = N3.frac (815946891343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P07LogY = N3.frac (-141782368217) (957729259559) := rfl
  have hBridge7 : q11EdgeS004G022082P07LogH0 = N3.frac (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044) (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495) := rfl
  have hBridge8 : q11EdgeS004G022082P07LogP6 = N3.frac (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961) (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407973445671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407973445670 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957729259559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957729259558 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141782368217 : Int) * 1 < (0 : Int) * 957729259559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141782368216 rfl
  have hBridge16 : q11EdgeS004G022082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082P07LogY) = N3.frac (141782368217) (957729259559) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141782368217) (957729259559))
  have hInt18 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141782368217 : Int) * (323769508900159967270917361558040734759807045035550264577007755512718710321279138467379613244555395072604678524809970989044 : Int) * (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) = (-45904807728319739169807873951800252272800193511101089467469085344168995813516957180622545368158603094637943979881519676721724080814548 : Int) * 957729259559 * 321390293576757574617844504158325056713104797807904082143421671136780077460515525067072610601827941367509878766503855218495 := rfl
  have hBridge22 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0) = N3.frac (-45904807728319739169807873951800252272800193511101089467469085344168995813516957180622545368158603094637943979881519676721724080814548) (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45904807728319739169807873951800252272800193511101089467469085344168995813516957180622545368158603094637943979881519676721724080814548 : Int) * (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) = (-91809615456639478339615747903600504545600387022202178934938170688337991627033914361245090736317206189275887959763039353443448161629096 : Int) * 1 * 307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) = N3.frac (-91809615456639478339615747903600504545600387022202178934938170688337991627033914361245090736317206189275887959763039353443448161629096) (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570368883626444112805796587590150012641487010202914592275056857660670449931326867128856914558270279645237988938676130436598682326738823506861445036345849479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141782368217 : Int) * (65988265657335398052512020000216097407117462910422566224051067467776678055821061923576346101366774782445485458907888375348886401036961 : Int) * (570368883626444112805796587590150012641487010202914592275056857660670449931326867128856914558270279645237988938676130436598682326738823506861445036345849479 : Int) = (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * 957729259559 * 595542923987806890523966477030491089947417478786985896640682814764593880365013352907091721506240426265654676689975873616806948752668043061342881 := rfl
  have hBridge32 : ((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) = N3.frac (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537) (570368883626444112805796587590150012641487010202914592275056857660670449931326867128856914558270279645237988938676130436598682326738823506861445036345849479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957729259559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141782368217 : Int) * (-141782368217 : Int) * (917245334615430392874481 : Int) = (20102239937220971759089 : Int) * 957729259559 * 957729259559 := rfl
  have hBridge37 : (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) = N3.frac (20102239937220971759089) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082P07LogY ^ 2) = (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogY) := pow_two q11EdgeS004G022082P07LogY
  have hBridge39 : (q11EdgeS004G022082P07LogY ^ 2) = N3.frac (20102239937220971759089) (917245334615430392874481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 917245334615430392874481 - (20102239937220971759089 : Int) * 1) * (917245334615430392874481 : Int) = (897143094678209421115392 : Int) * 1 * 917245334615430392874481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2)) = N3.frac (897143094678209421115392) (917245334615430392874481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (570368883626444112805796587590150012641487010202914592275056857660670449931326867128856914558270279645237988938676130436598682326738823506861445036345849479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (917245334615430392874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (557868746837859825982371219378335710702109241002687362933221230780939502349375216518154226418714464496779681490325793440482323275947803936141220861683171328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (897143094678209421115392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * 917245334615430392874481 * (557868746837859825982371219378335710702109241002687362933221230780939502349375216518154226418714464496779681490325793440482323275947803936141220861683171328 : Int) = (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * 570368883626444112805796587590150012641487010202914592275056857660670449931326867128856914558270279645237988938676130436598682326738823506861445036345849479 * (897143094678209421115392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))) = N3.frac (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537) (557868746837859825982371219378335710702109241002687362933221230780939502349375216518154226418714464496779681490325793440482323275947803936141220861683171328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (557868746837859825982371219378335710702109241002687362933221230780939502349375216518154226418714464496779681490325793440482323275947803936141220861683171328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * (278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 : Int) = (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * 1 * 557868746837859825982371219378335710702109241002687362933221230780939502349375216518154226418714464496779681490325793440482323275947803936141220861683171328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2)))) = N3.frac (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537) (278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G022082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G022082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815946891343 : Int) * 549755813888 - (407973445671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G022082P07LogUp - q11EdgeS004G022082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815946891342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407973445671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (815946891342 : Int) = (1 : Int) * 1099511627776 * (407973445671 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082P07LogUp - q11EdgeS004G022082P07LogDown) / q11EdgeS004G022082P07LogDown) = N3.frac (1) (815946891342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-91809615456639478339615747903600504545600387022202178934938170688337991627033914361245090736317206189275887959763039353443448161629096 : Int) * 278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 - (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * 307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705) * (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) = (-1247975190018913991597853162527236053076106269040801301751039969294461420946325858206845478162333439662374721825959757570155387819713097837193228135719734807 : Int) * 307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 * 278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) = N3.frac (-1247975190018913991597853162527236053076106269040801301751039969294461420946325858206845478162333439662374721825959757570155387819713097837193228135719734807) (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1247975190018913991597853162527236053076106269040801301751039969294461420946325858206845478162333439662374721825959757570155387819713097837193228135719734807 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960) * (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 : Int) = (157562582724559720609753403194949082597594104168252540879090996235967323629409856214175840241044671091501478446635470352667297799189142628459718980480057270238428427228057 : Int) * 4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogK : Rat) * L2.lo)) = N3.frac (157562582724559720609753403194949082597594104168252540879090996235967323629409856214175840241044671091501478446635470352667297799189142628459718980480057270238428427228057) (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-91809615456639478339615747903600504545600387022202178934938170688337991627033914361245090736317206189275887959763039353443448161629096 : Int) * 278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 + (9355972579429542953749523921489107142146667082936372771444475769128222750435485481912459816455416469174395887064197452319649717552726335128668537 : Int) * 307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705) * (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) = (-1247975189738234814214966873914750335431433054776401289262948786151127147872479175693780913704959645168712227750727880958229464250123606310611438081859678697 : Int) * 307804887896717665670792909356150153071478540296534382908912750740542785397682198880911555163377807657822502090661593509528154512343705 * 278934373418929912991185609689167855351054620501343681466610615390469751174687608259077113209357232248389840745162896720241161637973901968070610430841585664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) = N3.frac (-1247975189738234814214966873914750335431433054776401289262948786151127147872479175693780913704959645168712227750727880958229464250123606310611438081859678697) (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815946891342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1247975189738234814214966873914750335431433054776401289262948786151127147872479175693780913704959645168712227750727880958229464250123606310611438081859678697 : Int) * 815946891342 + (1 : Int) * 4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960) * (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) = (-1247975189733107010376652794497338388966178820307912002355062499346828203440583782551199419796034038659736876979207780090147881040905010284345252224748515817 : Int) * 4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 * 815946891342 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogUp - q11EdgeS004G022082P07LogDown) / q11EdgeS004G022082P07LogDown)) = N3.frac (-1247975189733107010376652794497338388966178820307912002355062499346828203440583782551199419796034038659736876979207780090147881040905010284345252224748515817) (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1247975189733107010376652794497338388966178820307912002355062499346828203440583782551199419796034038659736876979207780090147881040905010284345252224748515817 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960) * (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 : Int) = (157562582751816398354178641196885195268949850711967714335878419298783311476522629621778446502671841189474729936741322094814109703141315003533303855161608966970096819072103 : Int) * 4184015601283948694867784145337517830265819307520155221999159230857046267620314123886156698140358483725847611177443450803617424569608529521059156462623784960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogUp - q11EdgeS004G022082P07LogDown) / q11EdgeS004G022082P07LogDown)) + ((q11EdgeS004G022082P07LogK : Rat) * L2.hi)) = N3.frac (157562582751816398354178641196885195268949850711967714335878419298783311476522629621778446502671841189474729936741322094814109703141315003533303855161608966970096819072103) (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (434169724149 : Int) * 399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 ≤ (157562582724559720609753403194949082597594104168252540879090996235967323629409856214175840241044671091501478446635470352667297799189142628459718980480057270238428427228057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79870389122158644930120715822251699989505837223473751935443555578156904748864372441817562307319233988493443459683407248653862091160928475462280882453559649592511647711232 rfl
  have hInt115 : (157562582724559720609753403194949082597594104168252540879090996235967323629409856214175840241044671091501478446635470352667297799189142628459718980480057270238428427228057 : Int) * 1099511627776 < ((434169724149 : Int)+1) * 399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319148432716596838207752375430792221506486757258962926187950383521826908310018734160484674072338366769663105152667385712811727867946330275554255492842440350407488352288767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogK : Rat) * L2.lo))) = N3.frac (434169724149) 1099511627776 := root129_rdn_cert (434169724149 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((434169724225 : Int)-1) * 399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 < (157562582751816398354178641196885195268949850711967714335878419298783311476522629621778446502671841189474729936741322094814109703141315003533303855161608966970096819072103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122492865754362954634627954684054198842017561023251220082068419215770236567619321730849754684002321520454905084140516422081430926613835490027928446184972254287731441532927 rfl
  have hInt119 : (157562582751816398354178641196885195268949850711967714335878419298783311476522629621778446502671841189474729936741322094814109703141315003533303855161608966970096819072103 : Int) * 1099511627776 ≤ (434169724225 : Int) * 399018821838755483137873091253043921495992594482436678123393939099983813058883106602302236379657600758156548612350792961465589959107258751016536375296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276525956084392528503245136568989722653975033459185458041325519884213576491263784871452481695655279237701643528210276539384159032493423260988607929111027745712268558467072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogUp - q11EdgeS004G022082P07LogDown) / q11EdgeS004G022082P07LogDown)) + ((q11EdgeS004G022082P07LogK : Rat) * L2.hi))) = N3.frac (434169724225) 1099511627776 := root129_rup_cert (434169724225 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082P07LogPositive.lo = N3.frac (434169724149) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G022082P07LogPositive.hi = N3.frac (434169724225) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (434169724149 : Int) * 1099511627776 = (434169724149 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogK : Rat) * L2.lo))) = q11EdgeS004G022082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (434169724225 : Int) * 1099511627776 = (434169724225 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082P07LogY * q11EdgeS004G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082P07LogY) * q11EdgeS004G022082P07LogP6) / ((1 : Rat) - (q11EdgeS004G022082P07LogY ^ 2))))) + ((q11EdgeS004G022082P07LogUp - q11EdgeS004G022082P07LogDown) / q11EdgeS004G022082P07LogDown)) + ((q11EdgeS004G022082P07LogK : Rat) * L2.hi))) = q11EdgeS004G022082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082P07LogValue : QI := ⟨((434169724149 : Rat) / 1099511627776), ((434169724225 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P07LogValue_exact : logI q11EdgeS004G022082P07LogArgument = q11EdgeS004G022082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P07LogArgument q11EdgeS004G022082P07LogK q11EdgeS004G022082P07LogPositive q11EdgeS004G022082P07LogValue q11EdgeS004G022082P07LogK_exact q11EdgeS004G022082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P07LogArgument = N3.frac (783887838639974701439099992622109740153449) (528155571521607568045290494522588812890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (528155571521607568045290494522588812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528155571521607568045290494522588812890624 rfl
  have hInt7 : (0 : Int) * 528155571521607568045290494522588812890625 < (783887838639974701439099992622109740153449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783887838639974701439099992622109740153448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P07LogPositive.lo = N3.frac (434169724149) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082P07LogPositive.hi = N3.frac (434169724225) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082P07LogValue.lo = N3.frac (434169724149) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082P07LogValue.hi = N3.frac (434169724225) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (434169724149 : Int) * 1099511627776 = (434169724149 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082P07LogPositive.lo = q11EdgeS004G022082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (434169724225 : Int) * 1099511627776 = (434169724225 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082P07LogPositive.hi = q11EdgeS004G022082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P07AtanMagnitude : Rat := ((671132165432334090643 : Rat) / 577468142118750000000)
def q11EdgeS004G022082P07AtanReduced : Rat := ((577468142118750000000 : Rat) / 671132165432334090643)
def q11EdgeS004G022082P07AtanRatio : Rat := ((296476072177997728071 : Rat) / 4416933088085586362572)
def q11EdgeS004G022082P07AtanDown : Rat := ((18450522241 : Rat) / 274877906944)
def q11EdgeS004G022082P07AtanUp : Rat := ((73802088965 : Rat) / 1099511627776)
def q11EdgeS004G022082P07AtanIndex : Nat := 3
theorem q11EdgeS004G022082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P07AtanArgument = q11EdgeS004G022082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P07AtanArgument = N3.frac (671132165432334090643) (577468142118750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (577468142118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577468142118749999999 rfl
  have hInt5 : (0 : Int) * 577468142118750000000 ≤ (671132165432334090643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671132165432334090643 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P07AtanMagnitude = N3.frac (671132165432334090643) (577468142118750000000) := rfl
  have hInt8 : (577468142118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (577468142118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (671132165432334090643 : Int) * 577468142118750000000 = (671132165432334090643 : Int) * 577468142118750000000 := rfl
  have hBridge11 : q11EdgeS004G022082P07AtanArgument = q11EdgeS004G022082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P07AtanMagnitude = q11EdgeS004G022082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P07AtanMagnitude = N3.frac (671132165432334090643) (577468142118750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (577468142118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577468142118749999999 rfl
  have hInt5 : (1 : Int) * 577468142118750000000 < (671132165432334090643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93664023313584090642 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (577468142118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 577468142118750000000 * (671132165432334090643 : Int) = (577468142118750000000 : Int) * 1 * (671132165432334090643 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P07AtanMagnitude) = N3.frac (577468142118750000000) (671132165432334090643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P07AtanReduced = N3.frac (577468142118750000000) (671132165432334090643) := rfl
  have hInt14 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (577468142118750000000 : Int) * 671132165432334090643 = (577468142118750000000 : Int) * 671132165432334090643 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P07AtanMagnitude) = q11EdgeS004G022082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P07AtanIndex_exact : atIdx q11EdgeS004G022082P07AtanReduced = q11EdgeS004G022082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P07AtanReduced = N3.frac (577468142118750000000) (671132165432334090643) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (671132165432334090643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671132165432334090642 rfl
  have hInt12 : (1 : Int) * 671132165432334090643 ≤ (577468142118750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3948612971517665909357 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (671132165432334090643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671132165432334090642 rfl
  have hInt24 : (3 : Int) * 671132165432334090643 ≤ (577468142118750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2606348640652997728071 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (671132165432334090643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671132165432334090642 rfl
  have hInt36 : (5 : Int) * 671132165432334090643 ≤ (577468142118750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1264084309788329546785 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G022082P07AtanIndex]
theorem q11EdgeS004G022082P07AtanRatio_exact : (q11EdgeS004G022082P07AtanReduced - (q11EdgeS004G022082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P07AtanReduced * ((q11EdgeS004G022082P07AtanIndex : Rat) / 4)) = q11EdgeS004G022082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P07AtanReduced = N3.frac (577468142118750000000) (671132165432334090643) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G022082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G022082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2684528661729336362572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((577468142118750000000 : Int) * 4 - (3 : Int) * 671132165432334090643) * (2684528661729336362572 : Int) = (296476072177997728071 : Int) * 671132165432334090643 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082P07AtanReduced - ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (296476072177997728071) (2684528661729336362572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (577468142118750000000 : Int) * (3 : Int) * (671132165432334090643 : Int) = (433101106589062500000 : Int) * 671132165432334090643 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082P07AtanReduced * ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (433101106589062500000) (671132165432334090643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 671132165432334090643 + (433101106589062500000 : Int) * 1) * (671132165432334090643 : Int) = (1104233272021396590643 : Int) * 1 * 671132165432334090643 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P07AtanReduced * ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1104233272021396590643) (671132165432334090643) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2684528661729336362572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (671132165432334090643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4416933088085586362572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1104233272021396590643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296476072177997728071 : Int) * 671132165432334090643 * (4416933088085586362572 : Int) = (296476072177997728071 : Int) * 2684528661729336362572 * (1104233272021396590643 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P07AtanReduced - ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P07AtanReduced * ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296476072177997728071) (4416933088085586362572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P07AtanRatio = N3.frac (296476072177997728071) (4416933088085586362572) := rfl
  have hInt35 : (4416933088085586362572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4416933088085586362572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296476072177997728071 : Int) * 4416933088085586362572 = (296476072177997728071 : Int) * 4416933088085586362572 := rfl
  have hBridge38 : ((q11EdgeS004G022082P07AtanReduced - ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P07AtanReduced * ((q11EdgeS004G022082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P07AtanDown_exact : rdn q11EdgeS004G022082P07AtanRatio = q11EdgeS004G022082P07AtanDown := by
  have hBridge1 : q11EdgeS004G022082P07AtanRatio = N3.frac (296476072177997728071) (4416933088085586362572) := rfl
  have hInt2 : 0 < (4416933088085586362572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73802088964 : Int) * 4416933088085586362572 ≤ (296476072177997728071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2137454427131114644688 rfl
  have hInt4 : (296476072177997728071 : Int) * 1099511627776 < ((73802088964 : Int)+1) * 4416933088085586362572 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2279478660954471717883 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P07AtanRatio) = N3.frac (73802088964) 1099511627776 := root129_rdn_cert (73802088964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73802088964 : Int) * 274877906944 = (18450522241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P07AtanRatio) = q11EdgeS004G022082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P07AtanUp_exact : rup q11EdgeS004G022082P07AtanRatio = q11EdgeS004G022082P07AtanUp := by
  have hBridge1 : q11EdgeS004G022082P07AtanRatio = N3.frac (296476072177997728071) (4416933088085586362572) := rfl
  have hInt2 : 0 < (4416933088085586362572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73802088965 : Int)-1) * 4416933088085586362572 < (296476072177997728071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2137454427131114644687 rfl
  have hInt4 : (296476072177997728071 : Int) * 1099511627776 ≤ (73802088965 : Int) * 4416933088085586362572 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2279478660954471717884 rfl
  have hBridge5 : (rup q11EdgeS004G022082P07AtanRatio) = N3.frac (73802088965) 1099511627776 := root129_rup_cert (73802088965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P07AtanUp = N3.frac (73802088965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73802088965 : Int) * 1099511627776 = (73802088965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P07AtanRatio) = q11EdgeS004G022082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P07AtanH0 : Rat := ((8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G022082P07AtanH1 : Rat := ((37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G022082P07AtanH2 : Rat := ((297973232294431810627446470406458977157827459147240395455609898829204933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G022082P07AtanH3 : Rat := ((563216828474378792241344604640830129777582833215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G022082P07AtanH4 : Rat := ((828072705046366836651767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G022082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P07AtanP1 : Rat := ((340421770965635662081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G022082P07AtanP2 : Rat := ((115886982147379703453924038622611221250561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G022082P07AtanP3 : Rat := ((39450451694474002244313961737489055472804191042315448027677441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G022082P07AtanP4 : Rat := ((13429792631227102104381242776618291979692534778015781222742850597751021352742814721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G022082P07AtanP5 : Rat := ((4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G022082P07AtanP6 : Rat := ((1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G022082P07AtanH6_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 6 0 = q11EdgeS004G022082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P07AtanH5_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 5 1 = q11EdgeS004G022082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-340421770965635662081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH6)) = q11EdgeS004G022082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P07AtanDown ^ 2) 5 0 q11EdgeS004G022082P07AtanH6 q11EdgeS004G022082P07AtanH5 q11EdgeS004G022082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f97130abf771f01 : q11EdgeS004G022082P07AtanH4 = N3.frac (828072705046366836651767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanH4_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 4 2 = q11EdgeS004G022082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH4 = N3.frac (828072705046366836651767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4f97130abf771f01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-340421770965635662081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-340421770965635662081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH5) = N3.frac (-340421770965635662081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-340421770965635662081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828072705046366836651767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH5)) = N3.frac (828072705046366836651767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828072705046366836651767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828072705046366836651767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH5)) = q11EdgeS004G022082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P07AtanDown ^ 2) 4 1 q11EdgeS004G022082P07AtanH5 q11EdgeS004G022082P07AtanH4 q11EdgeS004G022082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_125b0c984c37650f : q11EdgeS004G022082P07AtanH3 = N3.frac (563216828474378792241344604640830129777582833215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanH3_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 3 3 = q11EdgeS004G022082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH3 = N3.frac (563216828474378792241344604640830129777582833215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_125b0c984c37650f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P07AtanH4 = N3.frac (828072705046366836651767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4f97130abf771f01
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-340421770965635662081 : Int) * (828072705046366836651767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-281893976740188665390948465881420604283547127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH4) = N3.frac (-281893976740188665390948465881420604283547127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-281893976740188665390948465881420604283547127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563216828474378792241344604640830129777582833215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH4)) = N3.frac (563216828474378792241344604640830129777582833215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563216828474378792241344604640830129777582833215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563216828474378792241344604640830129777582833215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH4)) = q11EdgeS004G022082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P07AtanDown ^ 2) 3 2 q11EdgeS004G022082P07AtanH4 q11EdgeS004G022082P07AtanH3 q11EdgeS004G022082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78e20aaa57fe2f3b : q11EdgeS004G022082P07AtanH2 = N3.frac (297973232294431810627446470406458977157827459147240395455609898829204933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanH2_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 2 4 = q11EdgeS004G022082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH2 = N3.frac (297973232294431810627446470406458977157827459147240395455609898829204933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78e20aaa57fe2f3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P07AtanH3 = N3.frac (563216828474378792241344604640830129777582833215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_125b0c984c37650f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-340421770965635662081 : Int) * (563216828474378792241344604640830129777582833215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-191731270186896683164278575682937550292239641977894442973386322820415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH3) = N3.frac (-191731270186896683164278575682937550292239641977894442973386322820415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-191731270186896683164278575682937550292239641977894442973386322820415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297973232294431810627446470406458977157827459147240395455609898829204933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH3)) = N3.frac (297973232294431810627446470406458977157827459147240395455609898829204933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297973232294431810627446470406458977157827459147240395455609898829204933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297973232294431810627446470406458977157827459147240395455609898829204933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH3)) = q11EdgeS004G022082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P07AtanDown ^ 2) 2 3 q11EdgeS004G022082P07AtanH3 q11EdgeS004G022082P07AtanH2 q11EdgeS004G022082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_892f6ebfc53a88ad : q11EdgeS004G022082P07AtanH1 = N3.frac (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanH1_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 1 5 = q11EdgeS004G022082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH1 = N3.frac (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_892f6ebfc53a88ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P07AtanH2 = N3.frac (297973232294431810627446470406458977157827459147240395455609898829204933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78e20aaa57fe2f3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-340421770965635662081 : Int) * (297973232294431810627446470406458977157827459147240395455609898829204933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-101436575438025217567149410220961268917784780584071040181706137118804999286188142216286245573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH2) = N3.frac (-101436575438025217567149410220961268917784780584071040181706137118804999286188142216286245573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-101436575438025217567149410220961268917784780584071040181706137118804999286188142216286245573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH2)) = N3.frac (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH2)) = q11EdgeS004G022082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P07AtanDown ^ 2) 1 4 q11EdgeS004G022082P07AtanH2 q11EdgeS004G022082P07AtanH1 q11EdgeS004G022082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dca17b455af1f31c : q11EdgeS004G022082P07AtanH0 = N3.frac (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanH0_exact : hsum (-q11EdgeS004G022082P07AtanDown ^ 2) 0 6 = q11EdgeS004G022082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge8 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (-340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P07AtanH0 = N3.frac (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dca17b455af1f31c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P07AtanH1 = N3.frac (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_892f6ebfc53a88ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-340421770965635662081 : Int) * (37542988267223277656673726911584347147313351134362430871574169366950161420340274188052897262907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12780450553270229497005687099195205454648400144063238001804819746662070371850497904242384145756490434107473667729467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH1) = N3.frac (-12780450553270229497005687099195205454648400144063238001804819746662070371850497904242384145756490434107473667729467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12780450553270229497005687099195205454648400144063238001804819746662070371850497904242384145756490434107473667729467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH1)) = N3.frac (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P07AtanDown ^ 2)) * q11EdgeS004G022082P07AtanH1)) = q11EdgeS004G022082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P07AtanDown ^ 2) 0 5 q11EdgeS004G022082P07AtanH1 q11EdgeS004G022082P07AtanH0 q11EdgeS004G022082P07AtanH1_exact hBridge33
theorem q11EdgeS004G022082P07AtanP0_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2fe4ec9c06b68466 : q11EdgeS004G022082P07AtanP1 = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanP1_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP1 = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2fe4ec9c06b68466
  have hBridge2 : q11EdgeS004G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge10 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (340421770965635662081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07AtanP0 * (q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340421770965635662081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (340421770965635662081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P07AtanP0 * (q11EdgeS004G022082P07AtanDown ^ 2)) = q11EdgeS004G022082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07AtanDown ^ 2) 0 q11EdgeS004G022082P07AtanP0 q11EdgeS004G022082P07AtanP1 q11EdgeS004G022082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3952819f2956cf7e : q11EdgeS004G022082P07AtanP2 = N3.frac (115886982147379703453924038622611221250561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanP2_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP2 = N3.frac (115886982147379703453924038622611221250561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3952819f2956cf7e
  have hBridge2 : q11EdgeS004G022082P07AtanP1 = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2fe4ec9c06b68466
  have hBridge3 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge10 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340421770965635662081 : Int) * (340421770965635662081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (115886982147379703453924038622611221250561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07AtanP1 * (q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (115886982147379703453924038622611221250561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115886982147379703453924038622611221250561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (115886982147379703453924038622611221250561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P07AtanP1 * (q11EdgeS004G022082P07AtanDown ^ 2)) = q11EdgeS004G022082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07AtanDown ^ 2) 1 q11EdgeS004G022082P07AtanP1 q11EdgeS004G022082P07AtanP2 q11EdgeS004G022082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8fa350b88015e6f : q11EdgeS004G022082P07AtanP3 = N3.frac (39450451694474002244313961737489055472804191042315448027677441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanP3_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP3 = N3.frac (39450451694474002244313961737489055472804191042315448027677441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e8fa350b88015e6f
  have hBridge2 : q11EdgeS004G022082P07AtanP2 = N3.frac (115886982147379703453924038622611221250561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3952819f2956cf7e
  have hBridge3 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge10 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115886982147379703453924038622611221250561 : Int) * (340421770965635662081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (39450451694474002244313961737489055472804191042315448027677441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07AtanP2 * (q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (39450451694474002244313961737489055472804191042315448027677441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39450451694474002244313961737489055472804191042315448027677441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (39450451694474002244313961737489055472804191042315448027677441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P07AtanP2 * (q11EdgeS004G022082P07AtanDown ^ 2)) = q11EdgeS004G022082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07AtanDown ^ 2) 2 q11EdgeS004G022082P07AtanP2 q11EdgeS004G022082P07AtanP3 q11EdgeS004G022082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_717fb7879fafe86e : q11EdgeS004G022082P07AtanP4 = N3.frac (13429792631227102104381242776618291979692534778015781222742850597751021352742814721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanP4_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP4 = N3.frac (13429792631227102104381242776618291979692534778015781222742850597751021352742814721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_717fb7879fafe86e
  have hBridge2 : q11EdgeS004G022082P07AtanP3 = N3.frac (39450451694474002244313961737489055472804191042315448027677441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e8fa350b88015e6f
  have hBridge3 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge10 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39450451694474002244313961737489055472804191042315448027677441 : Int) * (340421770965635662081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (13429792631227102104381242776618291979692534778015781222742850597751021352742814721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07AtanP3 * (q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (13429792631227102104381242776618291979692534778015781222742850597751021352742814721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13429792631227102104381242776618291979692534778015781222742850597751021352742814721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (13429792631227102104381242776618291979692534778015781222742850597751021352742814721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P07AtanP3 * (q11EdgeS004G022082P07AtanDown ^ 2)) = q11EdgeS004G022082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07AtanDown ^ 2) 3 q11EdgeS004G022082P07AtanP3 q11EdgeS004G022082P07AtanP4 q11EdgeS004G022082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_727cf201dff41bcf : q11EdgeS004G022082P07AtanP5 = N3.frac (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanP5_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP5 = N3.frac (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_727cf201dff41bcf
  have hBridge2 : q11EdgeS004G022082P07AtanP4 = N3.frac (13429792631227102104381242776618291979692534778015781222742850597751021352742814721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_717fb7879fafe86e
  have hBridge3 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge10 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13429792631227102104381242776618291979692534778015781222742850597751021352742814721 : Int) * (340421770965635662081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07AtanP4 * (q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P07AtanP4 * (q11EdgeS004G022082P07AtanDown ^ 2)) = q11EdgeS004G022082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07AtanDown ^ 2) 4 q11EdgeS004G022082P07AtanP4 q11EdgeS004G022082P07AtanP5 q11EdgeS004G022082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2564eaf6f934e78 : q11EdgeS004G022082P07AtanP6 = N3.frac (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanP6_exact : (q11EdgeS004G022082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P07AtanP6 = N3.frac (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c2564eaf6f934e78
  have hBridge2 : q11EdgeS004G022082P07AtanP5 = N3.frac (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_727cf201dff41bcf
  have hBridge3 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18450522241 : Int) * (18450522241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (340421770965635662081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P07AtanDown ^ 2) = (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanDown) := pow_two q11EdgeS004G022082P07AtanDown
  have hBridge10 : (q11EdgeS004G022082P07AtanDown ^ 2) = N3.frac (340421770965635662081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4571793791223574069409705236851283309541139906944462358961272719821700979977077455654652308428348294401 : Int) * (340421770965635662081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P07AtanP5 * (q11EdgeS004G022082P07AtanDown ^ 2)) = N3.frac (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P07AtanP5 * (q11EdgeS004G022082P07AtanDown ^ 2)) = q11EdgeS004G022082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P07AtanDown ^ 2) 5 q11EdgeS004G022082P07AtanP5 q11EdgeS004G022082P07AtanP6 q11EdgeS004G022082P07AtanP5_exact hBridge19
def q11EdgeS004G022082P07AtanSeries : QI := ⟨((154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559 : Rat) / (45045 * 2 ^ 494)), ((154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G022082P07AtanShifted : QI := ⟨((156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G022082P07AtanPositive : QI := ⟨((189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G022082P07AtanValue : QI := ⟨((472940162011 : Rat) / 549755813888), ((118235040503 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_403dcba0ced9e51e : q11EdgeS004G022082P07AtanSeries.lo = N3.frac (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a1fdeb1fe626636 : q11EdgeS004G022082P07AtanSeries.hi = N3.frac (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanSeries_exact : atser q11EdgeS004G022082P07AtanRatio = q11EdgeS004G022082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P07AtanRatio q11EdgeS004G022082P07AtanDown q11EdgeS004G022082P07AtanUp q11EdgeS004G022082P07AtanH0 q11EdgeS004G022082P07AtanP6 q11EdgeS004G022082P07AtanSeries
    q11EdgeS004G022082P07AtanDown_exact q11EdgeS004G022082P07AtanUp_exact q11EdgeS004G022082P07AtanH0_exact q11EdgeS004G022082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P07AtanDown = N3.frac (18450522241) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G022082P07AtanUp = N3.frac (73802088965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P07AtanH0 = N3.frac (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dca17b455af1f31c
  have hBridge7 : q11EdgeS004G022082P07AtanP6 = N3.frac (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c2564eaf6f934e78
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (18450522241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18450522241 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18450522241 : Int) * (8520216516353409174912173934588156159207932635616110056025747470610302050768014175130159651677758053028077900483090373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (157202444333114116197890524401779254390647098037064787326606809775144871831423156669642279723161287922411408700343843571449485893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanH0) = N3.frac (157202444333114116197890524401779254390647098037064787326606809775144871831423156669642279723161287922411408700343843571449485893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18450522241 : Int) * (1556338138898026674920535745516767256239394613282932666285738460426569198257963104952824960664263343693532631583176740308481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) = N3.frac (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) / (13 : Rat)) = N3.frac (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((157202444333114116197890524401779254390647098037064787326606809775144871831423156669642279723161287922411408700343843571449485893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanH0) - ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) / (13 : Rat))) = N3.frac (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((157202444333114116197890524401779254390647098037064787326606809775144871831423156669642279723161287922411408700343843571449485893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (28715251446254588396632621680292630299665496332752343185010448325209513339784086723289514192515940956698550906884661488495509891425921 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (154412451261926993546738082028879093832783660774023118472261498697563413242593104314182116250076299261784906943243751406369145435542151902358336848046089 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanH0) + ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) / (13 : Rat))) = N3.frac (154412451261926993546738082028879093832783660774023118472261498697563413242593104314182116250076299261784906943243751406369145435542151902358336848046089) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73802088965 : Int) * 274877906944 - (18450522241 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G022082P07AtanUp - q11EdgeS004G022082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((154412451261926993546738082028879093832783660774023118472261498697563413242593104314182116250076299261784906943243751406369145435542151902358336848046089 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanH0) + ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P07AtanUp - q11EdgeS004G022082P07AtanDown)) = N3.frac (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082P07AtanSeries.lo = N3.frac (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_403dcba0ced9e51e
  have hBridge52 : q11EdgeS004G022082P07AtanSeries.hi = N3.frac (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a1fdeb1fe626636
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanH0) - ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) / (13 : Rat))) = q11EdgeS004G022082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanH0) + ((q11EdgeS004G022082P07AtanDown * q11EdgeS004G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P07AtanUp - q11EdgeS004G022082P07AtanDown)) = q11EdgeS004G022082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e20c22099ef20b5c : q11EdgeS004G022082P07AtanShifted.lo = N3.frac (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_849375dd774373e8 : q11EdgeS004G022082P07AtanShifted.hi = N3.frac (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanShifted_exact : atanS q11EdgeS004G022082P07AtanReduced = q11EdgeS004G022082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P07AtanReduced q11EdgeS004G022082P07AtanRatio q11EdgeS004G022082P07AtanIndex q11EdgeS004G022082P07AtanSeries q11EdgeS004G022082P07AtanShifted
    q11EdgeS004G022082P07AtanIndex_exact q11EdgeS004G022082P07AtanRatio_exact q11EdgeS004G022082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P07AtanSeries.lo = N3.frac (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_403dcba0ced9e51e
  have hBridge9 : q11EdgeS004G022082P07AtanSeries.hi = N3.frac (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a1fdeb1fe626636
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (154412451261926794550045559484581505168715416346095141790371912723825141120186210612254671546355306865451552807772921485411360724838036628474789266413559 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G022082P07AtanSeries.lo) = N3.frac (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (154412451264022382368235401221505928452067831286020544078159754187187715708006985705098468855274908918066601651127562464657418074583180134701437467535369 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G022082P07AtanSeries.hi) = N3.frac (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P07AtanShifted.lo = N3.frac (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e20c22099ef20b5c
  have hBridge21 : q11EdgeS004G022082P07AtanShifted.hi = N3.frac (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_849375dd774373e8
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G022082P07AtanSeries.lo) = q11EdgeS004G022082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G022082P07AtanSeries.hi) = q11EdgeS004G022082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4fbcdd604f1cbea7 : q11EdgeS004G022082P07AtanPositive.lo = N3.frac (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a7a6f2369ef6241 : q11EdgeS004G022082P07AtanPositive.hi = N3.frac (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P07AtanPositive_exact : atanP q11EdgeS004G022082P07AtanMagnitude = q11EdgeS004G022082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P07AtanMagnitude q11EdgeS004G022082P07AtanReduced q11EdgeS004G022082P07AtanShifted q11EdgeS004G022082P07AtanPositive
    q11EdgeS004G022082P07AtanReduced_exact q11EdgeS004G022082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P07AtanMagnitude = N3.frac (671132165432334090643) (577468142118750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (577468142118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577468142118749999999 rfl
  have hInt7 : (1 : Int) * 577468142118750000000 < (671132165432334090643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93664023313584090642 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P07AtanShifted.lo = N3.frac (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e20c22099ef20b5c
  have hBridge24 : q11EdgeS004G022082P07AtanShifted.hi = N3.frac (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_849375dd774373e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (156114337010703632531439619395332085327448719656874078318933284118719225691238140804379174114622290400225578181154481867011796884710762631965170435918087719949455175609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P07AtanShifted.hi) = N3.frac (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (156114337010503781703221755729668120578068818536734680712336902909495933478956310991825808027796706380963860344173189238618311694631825924294011412584142970817526517831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P07AtanShifted.lo) = N3.frac (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P07AtanPositive.lo = N3.frac (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fbcdd604f1cbea7
  have hBridge46 : q11EdgeS004G022082P07AtanPositive.hi = N3.frac (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a7a6f2369ef6241
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P07AtanShifted.hi) = q11EdgeS004G022082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P07AtanShifted.lo) = q11EdgeS004G022082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P07AtanValue_exact : atanI q11EdgeS004G022082P07AtanArgument = q11EdgeS004G022082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P07AtanArgument q11EdgeS004G022082P07AtanMagnitude q11EdgeS004G022082P07AtanPositive q11EdgeS004G022082P07AtanValue
    q11EdgeS004G022082P07AtanMagnitude_exact q11EdgeS004G022082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P07AtanArgument = N3.frac (671132165432334090643) (577468142118750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (577468142118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577468142118749999999 rfl
  have hInt7 : (0 : Int) * 577468142118750000000 ≤ (671132165432334090643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671132165432334090643 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P07AtanPositive.lo = N3.frac (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fbcdd604f1cbea7
  have hBridge10 : q11EdgeS004G022082P07AtanPositive.hi = N3.frac (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a7a6f2369ef6241
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (945880324022 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119110508654444582005944171202097448035865047183145328231531830896674597293571935183897402519275820957467800602501589554062876258941195102923263268075036313280741113856 rfl
  have hInt13 : (189017015212163631768742374862019647774894255690345724982874690557660591350288618650357028061291272247574224032720768568016118584991303780708776361610997918327552757831 : Int) * 1099511627776 < ((945880324022 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100606934234592714966843402572954389842956208029891586597297427300708012042578599750976329375247610043929705823066787521445645716798712415235863259924963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P07AtanPositive.lo) = N3.frac (945880324022) 1099511627776 := root129_rdn_cert (945880324022 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((945880324024 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119131376419521733637117291544248489467803268051590058563992537078106474890671626711982751385137162179241491883038559760015347987410298761748360779844085240030480564223 rfl
  have hInt17 : (189017015212363482598058825742128799009138094679360381778865178042949068136714594753897307194797608941510310529174678351416591307198082373757477994823642205050277048249 : Int) * 1099511627776 ≤ (945880324024 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 100586066469515563335670282230803348411017987161446856264836721119276134445478908222890980509386268822156014542529817315493173988329608756410765748155914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G022082P07AtanPositive.hi) = N3.frac (945880324024) 1099511627776 := root129_rup_cert (945880324024 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P07AtanValue.lo = N3.frac (472940162011) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G022082P07AtanValue.hi = N3.frac (118235040503) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (945880324022 : Int) * 549755813888 = (472940162011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P07AtanPositive.lo) = q11EdgeS004G022082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (945880324024 : Int) * 137438953472 = (118235040503 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P07AtanPositive.hi) = q11EdgeS004G022082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P07 : EV := ⟨⟨((-15827199137 : Rat) / 274877906944), ((-63308796511 : Rat) / 1099511627776)⟩, ⟨((434169724149 : Rat) / 2199023255552), ((434169724225 : Rat) / 2199023255552)⟩, ⟨((472940162011 : Rat) / 549755813888), ((118235040503 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G022082P07AtU_exact : edge q11EdgeS004G022082P07U q11EdgeS004G022082Y = q11EdgeS004G022082P07 := by
  refine q11Edge082_exact q11EdgeS004G022082P07U q11EdgeS004G022082Y q11EdgeS004G022082P07LogArgument q11EdgeS004G022082P07AtanArgument q11EdgeS004G022082P07LogValue q11EdgeS004G022082P07AtanValue q11EdgeS004G022082P07
    q11EdgeS004G022082P07LogArgument_exact q11EdgeS004G022082P07AtanArgument_exact q11EdgeS004G022082P07LogValue_exact q11EdgeS004G022082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P07U = N3.frac (671132165432334090643) (726743126229349050625) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (726743126229349050625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726743126229349050624 rfl
  have hInt18 : (0 : Int) * 726743126229349050625 ≤ (671132165432334090643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671132165432334090643 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P07LogValue.lo = N3.frac (434169724149) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082P07LogValue.hi = N3.frac (434169724225) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (434169724149 : Int) * (2199023255552 : Int) = (434169724149 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) = N3.frac (434169724149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (434169724225 : Int) * (2199023255552 : Int) = (434169724225 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) = N3.frac (434169724225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P07AtanValue.lo = N3.frac (472940162011) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G022082P07AtanValue.hi = N3.frac (118235040503) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((434169724149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1764853531403 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1764853531403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (671132165432334090643 : Int) * (-1764853531403 : Int) * (1598125035390901231515147960320000 : Int) = (-1184449972201397224112203248962129 : Int) * 726743126229349050625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1184449972201397224112203248962129) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (472940162011 : Int) * (4994140735596566348484837376 : Int) = (3413848458622909972510078125 : Int) * 1162789001966958481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.lo) = N3.frac (3413848458622909972510078125) (4994140735596566348484837376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1184449972201397224112203248962129 : Int) * 4994140735596566348484837376 + (3413848458622909972510078125 : Int) * 1598125035390901231515147960320000) * (1598125035390901231515147960320000 : Int) = (-92018465442066032908978248962129 : Int) * 1598125035390901231515147960320000 * 4994140735596566348484837376 := rfl
  have hBridge57 : ((q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.lo)) = N3.frac (-92018465442066032908978248962129) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((434169724225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1764853531327 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1764853531327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (726743126229349050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (671132165432334090643 : Int) * (-1764853531327 : Int) * (1598125035390901231515147960320000 : Int) = (-1184449972150391179539345858073261 : Int) * 726743126229349050625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1184449972150391179539345858073261) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1248535183899141587121209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (118235040503 : Int) * (1248535183899141587121209344 : Int) = (853462114657532081071640625 : Int) * 1162789001966958481 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.hi) = N3.frac (853462114657532081071640625) (1248535183899141587121209344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1248535183899141587121209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1598125035390901231515147960320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1184449972150391179539345858073261 : Int) * 1248535183899141587121209344 + (853462114657532081071640625 : Int) * 1598125035390901231515147960320000) * (1598125035390901231515147960320000 : Int) = (-92018465388750115767645858073261 : Int) * 1598125035390901231515147960320000 * 1248535183899141587121209344 := rfl
  have hBridge77 : ((q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.hi)) = N3.frac (-92018465388750115767645858073261) (1598125035390901231515147960320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1598125035390901231515147960320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-63308796548 : Int) * 1598125035390901231515147960320000 ≤ (-92018465442066032908978248962129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172238448125689038687417606864896 rfl
  have hInt80 : (-92018465442066032908978248962129 : Int) * 1099511627776 < ((-63308796548 : Int)+1) * 1598125035390901231515147960320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425886587265212192827730353455103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.lo))) = N3.frac (-63308796548) 1099511627776 := root129_rdn_cert (-63308796548 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1598125035390901231515147960320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-63308796511 : Int)-1) * 1598125035390901231515147960320000 < (-92018465388750115767645858073261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261208016489962459835257233342463 rfl
  have hInt84 : (-92018465388750115767645858073261 : Int) * 1099511627776 ≤ (-63308796511 : Int) * 1598125035390901231515147960320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336917018900938771679890726977536 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.hi))) = N3.frac (-63308796511) 1099511627776 := root129_rup_cert (-63308796511 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P07.g.lo = N3.frac (-15827199137) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-63308796548 : Int) * 274877906944 = (-15827199137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.lo))) = q11EdgeS004G022082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P07.g.hi = N3.frac (-63308796511) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-63308796511 : Int) * 1099511627776 = (-63308796511 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P07AtanValue.hi))) = q11EdgeS004G022082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P07.l.lo = N3.frac (434169724149) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (434169724149 : Int) * 2199023255552 = (434169724149 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.lo) = q11EdgeS004G022082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P07.l.hi = N3.frac (434169724225) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (434169724225 : Int) * 2199023255552 = (434169724225 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P07LogValue.hi) = q11EdgeS004G022082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P07.a.lo = N3.frac (472940162011) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (472940162011 : Int) * 549755813888 = (472940162011 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G022082P07AtanValue.lo = q11EdgeS004G022082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P07.a.hi = N3.frac (118235040503) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (118235040503 : Int) * 137438953472 = (118235040503 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G022082P07AtanValue.hi = q11EdgeS004G022082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P07_exact : edge (q11EdgeS004G022082X - pinnedEdge 7) q11EdgeS004G022082Y = q11EdgeS004G022082P07 := by
  rw [q11EdgeS004G022082P07U_exact]
  exact q11EdgeS004G022082P07AtU_exact

end Li2Lean.P0.Q11Data
end
