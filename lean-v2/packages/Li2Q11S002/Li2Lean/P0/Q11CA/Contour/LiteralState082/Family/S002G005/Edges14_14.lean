/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082E0U : Rat := ((481150443751579851089 : Rat) / 200862558245140805000)
def q11EdgeS002G005082E0LogArgument : Rat := ((232410417861010785267665037416963414485921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082E0AtanArgument : Rat := ((481150443751579851089 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082E0U_exact : q11EdgeS002G005082X = q11EdgeS002G005082E0U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082E0U = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481150443751579851089 : Int) * 200862558245140805000 = (481150443751579851089 : Int) * 200862558245140805000 := rfl
  have hBridge6 : q11EdgeS002G005082X = q11EdgeS002G005082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G005082E0LogArgument_exact : q11EdgeS002G005082E0U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082E0LogArgument := by
  have hBridge1 : q11EdgeS002G005082E0U = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481150443751579851089 : Int) * (481150443751579851089 : Int) * (40345767304782582385052394276048025000000 : Int) = (231505749522342206167565037416963414485921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082E0U * q11EdgeS002G005082E0U) = N3.frac (231505749522342206167565037416963414485921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0U ^ 2) = (q11EdgeS002G005082E0U * q11EdgeS002G005082E0U) := pow_two q11EdgeS002G005082E0U
  have hBridge8 : (q11EdgeS002G005082E0U ^ 2) = N3.frac (231505749522342206167565037416963414485921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231505749522342206167565037416963414485921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (232410417861010785267665037416963414485921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082E0U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (232410417861010785267665037416963414485921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082E0LogArgument = N3.frac (232410417861010785267665037416963414485921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232410417861010785267665037416963414485921 : Int) * 40345767304782582385052394276048025000000 = (232410417861010785267665037416963414485921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082E0U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082E0AtanArgument_exact : q11EdgeS002G005082E0U / q11EdgeS002G005082Y = q11EdgeS002G005082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G005082E0U = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481150443751579851089 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (481150443751579851089 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082E0U / q11EdgeS002G005082Y) = N3.frac (481150443751579851089) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082E0AtanArgument = N3.frac (481150443751579851089) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481150443751579851089 : Int) * 30077705010000000000 = (481150443751579851089 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082E0U / q11EdgeS002G005082Y) = q11EdgeS002G005082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082E0LogK : Int := 3
def q11EdgeS002G005082E0LogDown : Rat := ((49482025533 : Rat) / 68719476736)
def q11EdgeS002G005082E0LogUp : Rat := ((791712408529 : Rat) / 1099511627776)
def q11EdgeS002G005082E0LogY : Rat := ((-19237451203 : Rat) / 118201502269)
theorem q11EdgeS002G005082E0LogK_exact : logRed q11EdgeS002G005082E0LogArgument = q11EdgeS002G005082E0LogK := by
  have hBridge1 : q11EdgeS002G005082E0LogArgument = N3.frac (232410417861010785267665037416963414485921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6097117091207596709003730216436523167519 : Int) * 232410417861010785267665037416963414485921 + (35122235257305248365215373693113413984798 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082E0LogArgument.num = (232410417861010785267665037416963414485921 : Int) ∧ q11EdgeS002G005082E0LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-6097117091207596709003730216436523167519) (35122235257305248365215373693113413984798) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 232410417861010785267665037416963414485921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232410417861010785267665037416963414485921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232410417861010785267665037416963414485921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322766138438260659080419154208384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232410417861010785267665037416963414485921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (232410417861010785267665037416963414485921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082E0LogArgument / pow2z (3 : Int)) = N3.frac (232410417861010785267665037416963414485921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322766138438260659080419154208384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322766138438260659080419154208384199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232410417861010785267665037416963414485921 : Int) * 3 ≤ (4 : Int) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593833300170010280518681504582646556542237 rfl
  have hBridge42 : (q11EdgeS002G005082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322766138438260659080419154208384200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322766138438260659080419154208384199999999 rfl
  have hInt45 : (2 : Int) * 322766138438260659080419154208384200000000 ≤ (232410417861010785267665037416963414485921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51698976706511037642156803834121843457763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G005082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232410417861010785267665037416963414485921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G005082E0LogDown_exact : rdn (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK) = q11EdgeS002G005082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogArgument = N3.frac (232410417861010785267665037416963414485921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322766138438260659080419154208384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232410417861010785267665037416963414485921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (232410417861010785267665037416963414485921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK) = N3.frac (232410417861010785267665037416963414485921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322766138438260659080419154208384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791712408528 : Int) * 322766138438260659080419154208384200000000 ≤ (232410417861010785267665037416963414485921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223085806715042926944888103273519344541696 rfl
  have hInt18 : (232410417861010785267665037416963414485921 : Int) * 1099511627776 < ((791712408528 : Int)+1) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99680331723217732135531050934864855458303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK)) = N3.frac (791712408528) 1099511627776 := root129_rdn_cert (791712408528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082E0LogDown = N3.frac (49482025533) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791712408528 : Int) * 68719476736 = (49482025533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK)) = q11EdgeS002G005082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082E0LogUp_exact : rup (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK) = q11EdgeS002G005082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogArgument = N3.frac (232410417861010785267665037416963414485921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322766138438260659080419154208384200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232410417861010785267665037416963414485921 : Int) * 1 * (322766138438260659080419154208384200000000 : Int) = (232410417861010785267665037416963414485921 : Int) * 40345767304782582385052394276048025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK) = N3.frac (232410417861010785267665037416963414485921) (322766138438260659080419154208384200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322766138438260659080419154208384200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791712408529 : Int)-1) * 322766138438260659080419154208384200000000 < (232410417861010785267665037416963414485921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223085806715042926944888103273519344541695 rfl
  have hInt18 : (232410417861010785267665037416963414485921 : Int) * 1099511627776 ≤ (791712408529 : Int) * 322766138438260659080419154208384200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99680331723217732135531050934864855458304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK)) = N3.frac (791712408529) 1099511627776 := root129_rup_cert (791712408529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082E0LogUp = N3.frac (791712408529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791712408529 : Int) * 1099511627776 = (791712408529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082E0LogArgument / pow2z q11EdgeS002G005082E0LogK)) = q11EdgeS002G005082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082E0LogY_exact : logCoordinate q11EdgeS002G005082E0LogDown = q11EdgeS002G005082E0LogY := by
  have hBridge1 : q11EdgeS002G005082E0LogDown = N3.frac (49482025533) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((49482025533 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19237451203 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082E0LogDown - (1 : Rat)) = N3.frac (-19237451203) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((49482025533 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (118201502269 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082E0LogDown + (1 : Rat)) = N3.frac (118201502269) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19237451203 : Int) * 68719476736 * (118201502269 : Int) = (-19237451203 : Int) * 68719476736 * (118201502269 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082E0LogDown - (1 : Rat)) / (q11EdgeS002G005082E0LogDown + (1 : Rat))) = N3.frac (-19237451203) (118201502269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082E0LogDown = ((q11EdgeS002G005082E0LogDown - (1 : Rat)) / (q11EdgeS002G005082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082E0LogDown = N3.frac (-19237451203) (118201502269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt23 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19237451203 : Int) * 118201502269 = (-19237451203 : Int) * 118201502269 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082E0LogDown = q11EdgeS002G005082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082E0LogH0 : Rat := ((1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108 : Rat) / 1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465)
def q11EdgeS002G005082E0LogH1 : Rat := ((44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027 : Rat) / 132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065)
def q11EdgeS002G005082E0LogH2 : Rat := ((1926553184398758227228901506342826750158177392922117805707873411879008 : Rat) / 9450204706838616119193989498870775635612328927656277593956337079637665)
def q11EdgeS002G005082E0LogH3 : Rat := ((19732106312732667632099906823532686623852228255 : Rat) / 135277391207784632556755869376282242340165520453)
def q11EdgeS002G005082E0LogH4 : Rat := ((157018262284222788956852 : Rat) / 1383187918726192802687739)
def q11EdgeS002G005082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082E0LogP1 : Rat := ((370079528787806147209 : Rat) / 13971595138648412148361)
def q11EdgeS002G005082E0LogP2 : Rat := ((136958857627804638849849000284288578489681 : Rat) / 195205470718303943083341802851778127474986321)
def q11EdgeS002G005082E0LogP3 : Rat := ((50685669494214170375669314741718604908637828066046980773450329 : Rat) / 2727331805725430337429722799096904945342663471185072898688697569881)
def q11EdgeS002G005082E0LogP4 : Rat := ((18757728682713260906484891964447010214725691605936262243529812197683514567023481761 : Rat) / 38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041)
def q11EdgeS002G005082E0LogP5 : Rat := ((6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049 : Rat) / 532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801)
def q11EdgeS002G005082E0LogP6 : Rat := ((2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241 : Rat) / 7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161)
theorem q11EdgeS002G005082E0LogH6_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 6 0 = q11EdgeS002G005082E0LogH6 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082E0LogH5_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 5 1 = q11EdgeS002G005082E0LogH5 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370079528787806147209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13971595138648412148361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH6)) = q11EdgeS002G005082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 5 0 q11EdgeS002G005082E0LogH6 q11EdgeS002G005082E0LogH5 q11EdgeS002G005082E0LogH6_exact hBridge32
theorem q11EdgeS002G005082E0LogH4_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 4 2 = q11EdgeS002G005082E0LogH4 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH4 = N3.frac (157018262284222788956852) (1383187918726192802687739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153687546525132533631971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370079528787806147209 : Int) * (1 : Int) * (153687546525132533631971 : Int) = (370079528787806147209 : Int) * 13971595138648412148361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH5) = N3.frac (370079528787806147209) (153687546525132533631971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153687546525132533631971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383187918726192802687739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153687546525132533631971 + (370079528787806147209 : Int) * 9) * (1383187918726192802687739 : Int) = (157018262284222788956852 : Int) * 9 * 153687546525132533631971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH5)) = N3.frac (157018262284222788956852) (1383187918726192802687739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383187918726192802687739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383187918726192802687739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157018262284222788956852 : Int) * 1383187918726192802687739 = (157018262284222788956852 : Int) * 1383187918726192802687739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH5)) = q11EdgeS002G005082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 4 1 q11EdgeS002G005082E0LogH5 q11EdgeS002G005082E0LogH4 q11EdgeS002G005082E0LogH5_exact hBridge32
theorem q11EdgeS002G005082E0LogH3_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 3 3 = q11EdgeS002G005082E0LogH3 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH3 = N3.frac (19732106312732667632099906823532686623852228255) (135277391207784632556755869376282242340165520453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E0LogH4 = N3.frac (157018262284222788956852) (1383187918726192802687739) := rfl
  have hInt19 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1383187918726192802687739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19325341601112090365250838482326034620023645779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370079528787806147209 : Int) * (157018262284222788956852 : Int) * (19325341601112090365250838482326034620023645779 : Int) = (58109244517225323835581191600950286261226068 : Int) * 13971595138648412148361 * 1383187918726192802687739 := rfl
  have hBridge23 : ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH4) = N3.frac (58109244517225323835581191600950286261226068) (19325341601112090365250838482326034620023645779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19325341601112090365250838482326034620023645779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135277391207784632556755869376282242340165520453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19325341601112090365250838482326034620023645779 + (58109244517225323835581191600950286261226068 : Int) * 7) * (135277391207784632556755869376282242340165520453 : Int) = (19732106312732667632099906823532686623852228255 : Int) * 7 * 19325341601112090365250838482326034620023645779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH4)) = N3.frac (19732106312732667632099906823532686623852228255) (135277391207784632556755869376282242340165520453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135277391207784632556755869376282242340165520453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135277391207784632556755869376282242340165520453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19732106312732667632099906823532686623852228255 : Int) * 135277391207784632556755869376282242340165520453 = (19732106312732667632099906823532686623852228255 : Int) * 135277391207784632556755869376282242340165520453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH4)) = q11EdgeS002G005082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 3 2 q11EdgeS002G005082E0LogH4 q11EdgeS002G005082E0LogH3 q11EdgeS002G005082E0LogH4_exact hBridge32
theorem q11EdgeS002G005082E0LogH2_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 2 4 = q11EdgeS002G005082E0LogH2 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH2 = N3.frac (1926553184398758227228901506342826750158177392922117805707873411879008) (9450204706838616119193989498870775635612328927656277593956337079637665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E0LogH3 = N3.frac (19732106312732667632099906823532686623852228255) (135277391207784632556755869376282242340165520453) := rfl
  have hInt19 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135277391207784632556755869376282242340165520453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1890040941367723223838797899774155127122465785531255518791267415927533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370079528787806147209 : Int) * (19732106312732667632099906823532686623852228255 : Int) * (1890040941367723223838797899774155127122465785531255518791267415927533 : Int) = (7302448606207000678020721313734324607142321478172457383321199190295 : Int) * 13971595138648412148361 * 135277391207784632556755869376282242340165520453 := rfl
  have hBridge23 : ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH3) = N3.frac (7302448606207000678020721313734324607142321478172457383321199190295) (1890040941367723223838797899774155127122465785531255518791267415927533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1890040941367723223838797899774155127122465785531255518791267415927533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9450204706838616119193989498870775635612328927656277593956337079637665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1890040941367723223838797899774155127122465785531255518791267415927533 + (7302448606207000678020721313734324607142321478172457383321199190295 : Int) * 5) * (9450204706838616119193989498870775635612328927656277593956337079637665 : Int) = (1926553184398758227228901506342826750158177392922117805707873411879008 : Int) * 5 * 1890040941367723223838797899774155127122465785531255518791267415927533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH3)) = N3.frac (1926553184398758227228901506342826750158177392922117805707873411879008) (9450204706838616119193989498870775635612328927656277593956337079637665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9450204706838616119193989498870775635612328927656277593956337079637665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9450204706838616119193989498870775635612328927656277593956337079637665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1926553184398758227228901506342826750158177392922117805707873411879008 : Int) * 9450204706838616119193989498870775635612328927656277593956337079637665 = (1926553184398758227228901506342826750158177392922117805707873411879008 : Int) * 9450204706838616119193989498870775635612328927656277593956337079637665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH3)) = q11EdgeS002G005082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 2 3 q11EdgeS002G005082E0LogH3 q11EdgeS002G005082E0LogH2 q11EdgeS002G005082E0LogH3_exact hBridge32
theorem q11EdgeS002G005082E0LogH1_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 1 5 = q11EdgeS002G005082E0LogH1 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH1 = N3.frac (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027) (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E0LogH2 = N3.frac (1926553184398758227228901506342826750158177392922117805707873411879008) (9450204706838616119193989498870775635612328927656277593956337079637665) := rfl
  have hInt19 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9450204706838616119193989498870775635612328927656277593956337079637665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370079528787806147209 : Int) * (1926553184398758227228901506342826750158177392922117805707873411879008 : Int) * (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) = (712977894666939850113404463542934182129591032869184061540303272867469855317314865744888672 : Int) * 13971595138648412148361 * 9450204706838616119193989498870775635612328927656277593956337079637665 := rfl
  have hBridge23 : ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH2) = N3.frac (712977894666939850113404463542934182129591032869184061540303272867469855317314865744888672) (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 + (712977894666939850113404463542934182129591032869184061540303272867469855317314865744888672 : Int) * 3) * (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) = (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027 : Int) * 3 * 132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH2)) = N3.frac (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027) (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027 : Int) * 132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 = (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027 : Int) * 132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH2)) = q11EdgeS002G005082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 1 4 q11EdgeS002G005082E0LogH2 q11EdgeS002G005082E0LogH1 q11EdgeS002G005082E0LogH2_exact hBridge32
theorem q11EdgeS002G005082E0LogH0_exact : hsum (q11EdgeS002G005082E0LogY ^ 2) 0 6 = q11EdgeS002G005082E0LogH0 := by
  have hBridge1 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt2 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge6 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge8 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E0LogH0 = N3.frac (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108) (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E0LogH1 = N3.frac (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027) (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065) := rfl
  have hInt19 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370079528787806147209 : Int) * (44724455941766523802777282272745842361960040336837519817079933816007515079020952569112761027 : Int) * (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) = (16551605580219951936634334495099510726480334059166790145973785327428229117270550373881105806906809816157200023643 : Int) * 13971595138648412148361 * 132034434141298751857991633427608724539491347911905007266618891629420135671110913110103617065 := rfl
  have hBridge23 : ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH1) = N3.frac (16551605580219951936634334495099510726480334059166790145973785327428229117270550373881105806906809816157200023643) (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 + (16551605580219951936634334495099510726480334059166790145973785327428229117270550373881105806906809816157200023643 : Int) * 1) * (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) = (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108 : Int) * 1 * 1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH1)) = N3.frac (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108) (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108 : Int) * 1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 = (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108 : Int) * 1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082E0LogY ^ 2) * q11EdgeS002G005082E0LogH1)) = q11EdgeS002G005082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 0 5 q11EdgeS002G005082E0LogH1 q11EdgeS002G005082E0LogH0 q11EdgeS002G005082E0LogH1_exact hBridge32
theorem q11EdgeS002G005082E0LogP0_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082E0LogP0 := by
  have hBridge1 : q11EdgeS002G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082E0LogP1_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082E0LogP1 := by
  have hBridge1 : q11EdgeS002G005082E0LogP1 = N3.frac (370079528787806147209) (13971595138648412148361) := rfl
  have hBridge2 : q11EdgeS002G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt4 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge8 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge10 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (370079528787806147209 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 1 * 13971595138648412148361 := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogP0 * (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370079528787806147209 : Int) * 13971595138648412148361 = (370079528787806147209 : Int) * 13971595138648412148361 := rfl
  have hBridge19 : (q11EdgeS002G005082E0LogP0 * (q11EdgeS002G005082E0LogY ^ 2)) = q11EdgeS002G005082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 0 q11EdgeS002G005082E0LogP0 q11EdgeS002G005082E0LogP1 q11EdgeS002G005082E0LogP0_exact hBridge19
theorem q11EdgeS002G005082E0LogP2_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082E0LogP2 := by
  have hBridge1 : q11EdgeS002G005082E0LogP2 = N3.frac (136958857627804638849849000284288578489681) (195205470718303943083341802851778127474986321) := rfl
  have hBridge2 : q11EdgeS002G005082E0LogP1 = N3.frac (370079528787806147209) (13971595138648412148361) := rfl
  have hBridge3 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt4 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge8 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge10 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge9.trans hBridge8
  have hInt11 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195205470718303943083341802851778127474986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370079528787806147209 : Int) * (370079528787806147209 : Int) * (195205470718303943083341802851778127474986321 : Int) = (136958857627804638849849000284288578489681 : Int) * 13971595138648412148361 * 13971595138648412148361 := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogP1 * (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (136958857627804638849849000284288578489681) (195205470718303943083341802851778127474986321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195205470718303943083341802851778127474986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195205470718303943083341802851778127474986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136958857627804638849849000284288578489681 : Int) * 195205470718303943083341802851778127474986321 = (136958857627804638849849000284288578489681 : Int) * 195205470718303943083341802851778127474986321 := rfl
  have hBridge19 : (q11EdgeS002G005082E0LogP1 * (q11EdgeS002G005082E0LogY ^ 2)) = q11EdgeS002G005082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 1 q11EdgeS002G005082E0LogP1 q11EdgeS002G005082E0LogP2 q11EdgeS002G005082E0LogP1_exact hBridge19
theorem q11EdgeS002G005082E0LogP3_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082E0LogP3 := by
  have hBridge1 : q11EdgeS002G005082E0LogP3 = N3.frac (50685669494214170375669314741718604908637828066046980773450329) (2727331805725430337429722799096904945342663471185072898688697569881) := rfl
  have hBridge2 : q11EdgeS002G005082E0LogP2 = N3.frac (136958857627804638849849000284288578489681) (195205470718303943083341802851778127474986321) := rfl
  have hBridge3 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt4 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge8 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge10 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge9.trans hBridge8
  have hInt11 : (195205470718303943083341802851778127474986321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2727331805725430337429722799096904945342663471185072898688697569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136958857627804638849849000284288578489681 : Int) * (370079528787806147209 : Int) * (2727331805725430337429722799096904945342663471185072898688697569881 : Int) = (50685669494214170375669314741718604908637828066046980773450329 : Int) * 195205470718303943083341802851778127474986321 * 13971595138648412148361 := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogP2 * (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (50685669494214170375669314741718604908637828066046980773450329) (2727331805725430337429722799096904945342663471185072898688697569881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2727331805725430337429722799096904945342663471185072898688697569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2727331805725430337429722799096904945342663471185072898688697569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50685669494214170375669314741718604908637828066046980773450329 : Int) * 2727331805725430337429722799096904945342663471185072898688697569881 = (50685669494214170375669314741718604908637828066046980773450329 : Int) * 2727331805725430337429722799096904945342663471185072898688697569881 := rfl
  have hBridge19 : (q11EdgeS002G005082E0LogP2 * (q11EdgeS002G005082E0LogY ^ 2)) = q11EdgeS002G005082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 2 q11EdgeS002G005082E0LogP2 q11EdgeS002G005082E0LogP3 q11EdgeS002G005082E0LogP2_exact hBridge19
theorem q11EdgeS002G005082E0LogP4_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082E0LogP4 := by
  have hBridge1 : q11EdgeS002G005082E0LogP4 = N3.frac (18757728682713260906484891964447010214725691605936262243529812197683514567023481761) (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041) := rfl
  have hBridge2 : q11EdgeS002G005082E0LogP3 = N3.frac (50685669494214170375669314741718604908637828066046980773450329) (2727331805725430337429722799096904945342663471185072898688697569881) := rfl
  have hBridge3 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt4 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge8 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge10 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge9.trans hBridge8
  have hInt11 : (2727331805725430337429722799096904945342663471185072898688697569881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50685669494214170375669314741718604908637828066046980773450329 : Int) * (370079528787806147209 : Int) * (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 : Int) = (18757728682713260906484891964447010214725691605936262243529812197683514567023481761 : Int) * 2727331805725430337429722799096904945342663471185072898688697569881 * 13971595138648412148361 := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogP3 * (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (18757728682713260906484891964447010214725691605936262243529812197683514567023481761) (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18757728682713260906484891964447010214725691605936262243529812197683514567023481761 : Int) * 38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 = (18757728682713260906484891964447010214725691605936262243529812197683514567023481761 : Int) * 38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 := rfl
  have hBridge19 : (q11EdgeS002G005082E0LogP3 * (q11EdgeS002G005082E0LogY ^ 2)) = q11EdgeS002G005082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 3 q11EdgeS002G005082E0LogP3 q11EdgeS002G005082E0LogP4 q11EdgeS002G005082E0LogP3_exact hBridge19
theorem q11EdgeS002G005082E0LogP5_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082E0LogP5 := by
  have hBridge1 : q11EdgeS002G005082E0LogP5 = N3.frac (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049) (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801) := rfl
  have hBridge2 : q11EdgeS002G005082E0LogP4 = N3.frac (18757728682713260906484891964447010214725691605936262243529812197683514567023481761) (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041) := rfl
  have hBridge3 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt4 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge8 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge10 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge9.trans hBridge8
  have hInt11 : (38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18757728682713260906484891964447010214725691605936262243529812197683514567023481761 : Int) * (370079528787806147209 : Int) * (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 : Int) = (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049 : Int) * 38105175798354618140834526241734119636216839224215009312155524279774930929613539137115041 * 13971595138648412148361 := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogP4 * (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049) (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049 : Int) * 532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 = (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049 : Int) * 532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 := rfl
  have hBridge19 : (q11EdgeS002G005082E0LogP4 * (q11EdgeS002G005082E0LogY ^ 2)) = q11EdgeS002G005082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 4 q11EdgeS002G005082E0LogP4 q11EdgeS002G005082E0LogP5 q11EdgeS002G005082E0LogP4_exact hBridge19
theorem q11EdgeS002G005082E0LogP6_exact : (q11EdgeS002G005082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082E0LogP6 := by
  have hBridge1 : q11EdgeS002G005082E0LogP6 = N3.frac (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241) (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161) := rfl
  have hBridge2 : q11EdgeS002G005082E0LogP5 = N3.frac (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049) (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801) := rfl
  have hBridge3 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hInt4 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge8 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge10 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge9.trans hBridge8
  have hInt11 : (532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6941851392028039319532865832564203902954465122500568830030292583344833600333557180808485777166092555049 : Int) * (370079528787806147209 : Int) * (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 : Int) = (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241 : Int) * 532390088941634510119414967379170137419883971350244472476155034089020761080477503812710323969639975886416597801 * 13971595138648412148361 := rfl
  have hBridge15 : (q11EdgeS002G005082E0LogP5 * (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241) (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241 : Int) * 7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 = (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241 : Int) * 7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 := rfl
  have hBridge19 : (q11EdgeS002G005082E0LogP5 * (q11EdgeS002G005082E0LogY ^ 2)) = q11EdgeS002G005082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0LogY ^ 2) 5 q11EdgeS002G005082E0LogP5 q11EdgeS002G005082E0LogP6 q11EdgeS002G005082E0LogP5_exact hBridge19
def q11EdgeS002G005082E0LogPositive : QI := ⟨((1925265048859 : Rat) / 1099511627776), ((481316262279 : Rat) / 274877906944)⟩
theorem q11EdgeS002G005082E0LogPositive_exact : logPos q11EdgeS002G005082E0LogArgument q11EdgeS002G005082E0LogK = q11EdgeS002G005082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082E0LogArgument q11EdgeS002G005082E0LogK q11EdgeS002G005082E0LogDown q11EdgeS002G005082E0LogUp q11EdgeS002G005082E0LogY q11EdgeS002G005082E0LogH0 q11EdgeS002G005082E0LogP6 q11EdgeS002G005082E0LogPositive
    q11EdgeS002G005082E0LogDown_exact q11EdgeS002G005082E0LogUp_exact q11EdgeS002G005082E0LogY_exact q11EdgeS002G005082E0LogH0_exact q11EdgeS002G005082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0LogDown = N3.frac (49482025533) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G005082E0LogUp = N3.frac (791712408529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082E0LogY = N3.frac (-19237451203) (118201502269) := rfl
  have hBridge7 : q11EdgeS002G005082E0LogH0 = N3.frac (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108) (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465) := rfl
  have hBridge8 : q11EdgeS002G005082E0LogP6 = N3.frac (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241) (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (49482025533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49482025532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (118201502269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118201502268 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19237451203 : Int) * 1 < (0 : Int) * 118201502269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19237451202 rfl
  have hBridge16 : q11EdgeS002G005082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082E0LogY) = N3.frac (19237451203) (118201502269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19237451203) (118201502269))
  have hInt18 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19237451203 : Int) * (1861283263762983529500407196463924036886378294787763887275850978445885166261125101084922378361709326262590711404108 : Int) * (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) = (-35806345961600973806456794410604772809500474501377957022954775798152520662089936087999636612776086247646595174997583263741924 : Int) * 118201502269 * 1844731658182763577563772861968824526159897960728597097129877193118456937143854550711041272554802516446433511380465 := rfl
  have hBridge22 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0) = N3.frac (-35806345961600973806456794410604772809500474501377957022954775798152520662089936087999636612776086247646595174997583263741924) (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35806345961600973806456794410604772809500474501377957022954775798152520662089936087999636612776086247646595174997583263741924 : Int) * (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) = (-71612691923201947612913588821209545619000949002755914045909551596305041324179872175999273225552172495293190349995166527483848 : Int) * 1 * 218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) = N3.frac (-71612691923201947612913588821209545619000949002755914045909551596305041324179872175999273225552172495293190349995166527483848) (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (879222818007004083733751298899484148233685147867774546274147837519855292836671830149882105045968598466381617864905138775143034492451740427091309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19237451203 : Int) * (2569037092076712953789207281022236699303867823942310392669662250843238258893884364988602894694969686179341419138251430208241 : Int) * (879222818007004083733751298899484148233685147867774546274147837519855292836671830149882105045968598466381617864905138775143034492451740427091309 : Int) = (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * 118201502269 * 7438338778521536488694179059084629748105229201126969530141783087593215543691626261202963738839556816448413948583172713035994878354161 := rfl
  have hBridge32 : ((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) = N3.frac (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923) (879222818007004083733751298899484148233685147867774546274147837519855292836671830149882105045968598466381617864905138775143034492451740427091309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (118201502269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19237451203 : Int) * (-19237451203 : Int) * (13971595138648412148361 : Int) = (370079528787806147209 : Int) * 118201502269 * 118201502269 := rfl
  have hBridge37 : (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) = N3.frac (370079528787806147209) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082E0LogY ^ 2) = (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogY) := pow_two q11EdgeS002G005082E0LogY
  have hBridge39 : (q11EdgeS002G005082E0LogY ^ 2) = N3.frac (370079528787806147209) (13971595138648412148361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13971595138648412148361 - (370079528787806147209 : Int) * 1) * (13971595138648412148361 : Int) = (13601515609860606001152 : Int) * 1 * 13971595138648412148361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2)) = N3.frac (13601515609860606001152) (13971595138648412148361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (879222818007004083733751298899484148233685147867774546274147837519855292836671830149882105045968598466381617864905138775143034492451740427091309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13971595138648412148361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (855933969242166768395983153456941767027799350368969030169519252915636594028402560009836370647158435819313031151429149339832109316226878734860288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13601515609860606001152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * 13971595138648412148361 * (855933969242166768395983153456941767027799350368969030169519252915636594028402560009836370647158435819313031151429149339832109316226878734860288 : Int) = (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * 879222818007004083733751298899484148233685147867774546274147837519855292836671830149882105045968598466381617864905138775143034492451740427091309 * (13601515609860606001152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))) = N3.frac (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923) (855933969242166768395983153456941767027799350368969030169519252915636594028402560009836370647158435819313031151429149339832109316226878734860288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (855933969242166768395983153456941767027799350368969030169519252915636594028402560009836370647158435819313031151429149339832109316226878734860288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * (427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 : Int) = (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * 1 * 855933969242166768395983153456941767027799350368969030169519252915636594028402560009836370647158435819313031151429149339832109316226878734860288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2)))) = N3.frac (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923) (427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G005082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G005082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791712408529 : Int) * 68719476736 - (49482025533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G005082E0LogUp - q11EdgeS002G005082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791712408528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49482025533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (791712408528 : Int) = (1 : Int) * 1099511627776 * (49482025533 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082E0LogUp - q11EdgeS002G005082E0LogDown) / q11EdgeS002G005082E0LogDown) = N3.frac (1) (791712408528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71612691923201947612913588821209545619000949002755914045909551596305041324179872175999273225552172495293190349995166527483848 : Int) * 427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 - (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * 218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085) * (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 : Int) = (-54113397077781243957101906309677851830757453642165571645309014307095285679465527538973209140535867871950887764652344544693296404266960174871076627 : Int) * 218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 * 427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) = N3.frac (-54113397077781243957101906309677851830757453642165571645309014307095285679465527538973209140535867871950887764652344544693296404266960174871076627) (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-54113397077781243957101906309677851830757453642165571645309014307095285679465527538973209140535867871950887764652344544693296404266960174871076627 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440) * (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 : Int) = (27514510015802881085107296552329491536955011918627300754631361879437046568004620014808189140176021117291632234596731515774512287130643208964207441116370024491869 : Int) * 164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogK : Rat) * L2.lo)) = N3.frac (27514510015802881085107296552329491536955011918627300754631361879437046568004620014808189140176021117291632234596731515774512287130643208964207441116370024491869) (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (54922429693039034305408919013487096717617124982008846102544152062086681450155830933964500449859332965072586165550037082639227014457891385486868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71612691923201947612913588821209545619000949002755914045909551596305041324179872175999273225552172495293190349995166527483848 : Int) * 427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 + (49421725697522783381157869016717586460773941332251991266062396449087941607973781226592889837839026907439304057348882199375996365963923 : Int) * 218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085) * (54922429693039034305408919013487096717617124982008846102544152062086681450155830933964500449859332965072586165550037082639227014457891385486868480 : Int) = (-18037799013242171723336454368728764229294970689123212273158327010742413471222604166944465865353114232271612348641360140178219036915814324359618639 : Int) * 218050053280386061430094855436208636036152028661869742669583992430082638841588114055277120541239137074590020512395671019775085 * 427966984621083384197991576728470883513899675184484515084759626457818297014201280004918185323579217909656515575714574669916054658113439367430144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) = N3.frac (-18037799013242171723336454368728764229294970689123212273158327010742413471222604166944465865353114232271612348641360140178219036915814324359618639) (54922429693039034305408919013487096717617124982008846102544152062086681450155830933964500449859332965072586165550037082639227014457891385486868480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (54922429693039034305408919013487096717617124982008846102544152062086681450155830933964500449859332965072586165550037082639227014457891385486868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791712408528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18037799013242171723336454368728764229294970689123212273158327010742413471222604166944465865353114232271612348641360140178219036915814324359618639 : Int) * 791712408528 + (1 : Int) * 54922429693039034305408919013487096717617124982008846102544152062086681450155830933964500449859332965072586165550037082639227014457891385486868480) * (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 : Int) = (-54113397039518400092735959627942625044712386754923405700189028768454396195576186611855175312821624214827798843023941475932721873049240982112051437 : Int) * 54922429693039034305408919013487096717617124982008846102544152062086681450155830933964500449859332965072586165550037082639227014457891385486868480 * 791712408528 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogUp - q11EdgeS002G005082E0LogDown) / q11EdgeS002G005082E0LogDown)) = N3.frac (-54113397039518400092735959627942625044712386754923405700189028768454396195576186611855175312821624214827798843023941475932721873049240982112051437) (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54113397039518400092735959627942625044712386754923405700189028768454396195576186611855175312821624214827798843023941475932721873049240982112051437 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440) * (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 : Int) = (27514510019451910231765263981392580725987923901961226937910260086479642345402942911353295452047134525907580856888023426465413834248607908375864605988551060722851 : Int) * 164767289079117102916226757040461290152851374946026538307632456186260044350467492801893501349577998895217758496650111247917681043373674156460605440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogUp - q11EdgeS002G005082E0LogDown) / q11EdgeS002G005082E0LogDown)) + ((q11EdgeS002G005082E0LogK : Rat) * L2.hi)) = N3.frac (27514510019451910231765263981392580725987923901961226937910260086479642345402942911353295452047134525907580856888023426465413834248607908375864605988551060722851) (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925265048859 : Int) * 15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 ≤ (27514510015802881085107296552329491536955011918627300754631361879437046568004620014808189140176021117291632234596731515774512287130643208964207441116370024491869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11903763892710746124277908377708263414138084485432285684561009132139810288495480225222628433419210354765875210855069330902676566340979747495676269387871466553344 rfl
  have hInt115 : (27514510015802881085107296552329491536955011918627300754631361879437046568004620014808189140176021117291632234596731515774512287130643208964207441116370024491869 : Int) * 1099511627776 < ((1925265048859 : Int)+1) * 15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3809669285153052295314639710409459111730462472158441006459237009890909883477509124323184302098100636065286144797750421591914292440231548248323730612128533446655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogK : Rat) * L2.lo))) = N3.frac (1925265048859) 1099511627776 := root129_rdn_cert (1925265048859 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925265049116 : Int)-1) * 15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 < (27514510019451910231765263981392580725987923901961226937910260086479642345402942911353295452047134525907580856888023426465413834248607908375864605988551060722851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414847203548348957332602652216118824611824484214533400590346947889604576171294313874384361809089631871535717467589556917544860568606895296654395073322209509375 rfl
  have hInt119 : (27514510019451910231765263981392580725987923901961226937910260086479642345402942911353295452047134525907580856888023426465413834248607908375864605988551060722851 : Int) * 1099511627776 ≤ (1925265049116 : Int) * 15713433177863798419592548088117722525868546957590726691020246142030720171972989349545812735517310990831161355652819752494590858781211295744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14298585974315449462259945435901603701256722473376193290429899194141115595801695035671428373708221358959625638185230195577045998212604400447345604926677790490624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogUp - q11EdgeS002G005082E0LogDown) / q11EdgeS002G005082E0LogDown)) + ((q11EdgeS002G005082E0LogK : Rat) * L2.hi))) = N3.frac (1925265049116) 1099511627776 := root129_rup_cert (1925265049116 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082E0LogPositive.lo = N3.frac (1925265048859) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082E0LogPositive.hi = N3.frac (481316262279) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925265048859 : Int) * 1099511627776 = (1925265048859 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogK : Rat) * L2.lo))) = q11EdgeS002G005082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925265049116 : Int) * 274877906944 = (481316262279 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082E0LogY * q11EdgeS002G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E0LogY) * q11EdgeS002G005082E0LogP6) / ((1 : Rat) - (q11EdgeS002G005082E0LogY ^ 2))))) + ((q11EdgeS002G005082E0LogUp - q11EdgeS002G005082E0LogDown) / q11EdgeS002G005082E0LogDown)) + ((q11EdgeS002G005082E0LogK : Rat) * L2.hi))) = q11EdgeS002G005082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082E0LogValue : QI := ⟨((1925265048859 : Rat) / 1099511627776), ((481316262279 : Rat) / 274877906944)⟩
theorem q11EdgeS002G005082E0LogValue_exact : logI q11EdgeS002G005082E0LogArgument = q11EdgeS002G005082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082E0LogArgument q11EdgeS002G005082E0LogK q11EdgeS002G005082E0LogPositive q11EdgeS002G005082E0LogValue q11EdgeS002G005082E0LogK_exact q11EdgeS002G005082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0LogArgument = N3.frac (232410417861010785267665037416963414485921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (232410417861010785267665037416963414485921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232410417861010785267665037416963414485920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082E0LogPositive.lo = N3.frac (1925265048859) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082E0LogPositive.hi = N3.frac (481316262279) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G005082E0LogValue.lo = N3.frac (1925265048859) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082E0LogValue.hi = N3.frac (481316262279) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1925265048859 : Int) * 1099511627776 = (1925265048859 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082E0LogPositive.lo = q11EdgeS002G005082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481316262279 : Int) * 274877906944 = (481316262279 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G005082E0LogPositive.hi = q11EdgeS002G005082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082E0AtanMagnitude : Rat := ((481150443751579851089 : Rat) / 30077705010000000000)
def q11EdgeS002G005082E0AtanReduced : Rat := ((30077705010000000000 : Rat) / 481150443751579851089)
def q11EdgeS002G005082E0AtanRatio : Rat := ((30077705010000000000 : Rat) / 481150443751579851089)
def q11EdgeS002G005082E0AtanDown : Rat := ((34366367967 : Rat) / 549755813888)
def q11EdgeS002G005082E0AtanUp : Rat := ((68732735935 : Rat) / 1099511627776)
def q11EdgeS002G005082E0AtanIndex : Nat := 0
theorem q11EdgeS002G005082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082E0AtanArgument = q11EdgeS002G005082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082E0AtanArgument = N3.frac (481150443751579851089) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (481150443751579851089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481150443751579851089 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082E0AtanMagnitude = N3.frac (481150443751579851089) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481150443751579851089 : Int) * 30077705010000000000 = (481150443751579851089 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082E0AtanArgument = q11EdgeS002G005082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082E0AtanMagnitude = q11EdgeS002G005082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G005082E0AtanMagnitude = N3.frac (481150443751579851089) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (481150443751579851089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451072738741579851088 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (481150443751579851089 : Int) = (30077705010000000000 : Int) * 1 * (481150443751579851089 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082E0AtanMagnitude) = N3.frac (30077705010000000000) (481150443751579851089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082E0AtanReduced = N3.frac (30077705010000000000) (481150443751579851089) := rfl
  have hInt14 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 481150443751579851089 = (30077705010000000000 : Int) * 481150443751579851089 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082E0AtanMagnitude) = q11EdgeS002G005082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082E0AtanIndex_exact : atIdx q11EdgeS002G005082E0AtanReduced = q11EdgeS002G005082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G005082E0AtanReduced = N3.frac (30077705010000000000) (481150443751579851089) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481150443751579851089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481150443751579851088 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30077705010000000000 : Int) * 8 < (1 : Int) * 481150443751579851089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240528803671579851088 rfl
  have hBridge13 : q11EdgeS002G005082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082E0AtanIndex]
theorem q11EdgeS002G005082E0AtanRatio_exact : (q11EdgeS002G005082E0AtanReduced - (q11EdgeS002G005082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082E0AtanReduced * ((q11EdgeS002G005082E0AtanIndex : Rat) / 4)) = q11EdgeS002G005082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G005082E0AtanReduced = N3.frac (30077705010000000000) (481150443751579851089) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 1 - (0 : Int) * 481150443751579851089) * (481150443751579851089 : Int) = (30077705010000000000 : Int) * 481150443751579851089 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082E0AtanReduced - ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (30077705010000000000) (481150443751579851089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481150443751579851089 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082E0AtanReduced * ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082E0AtanReduced * ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30077705010000000000 : Int) * 1 * (481150443751579851089 : Int) = (30077705010000000000 : Int) * 481150443751579851089 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082E0AtanReduced - ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082E0AtanReduced * ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30077705010000000000) (481150443751579851089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082E0AtanRatio = N3.frac (30077705010000000000) (481150443751579851089) := rfl
  have hInt35 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481150443751579851089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30077705010000000000 : Int) * 481150443751579851089 = (30077705010000000000 : Int) * 481150443751579851089 := rfl
  have hBridge38 : ((q11EdgeS002G005082E0AtanReduced - ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082E0AtanReduced * ((q11EdgeS002G005082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082E0AtanDown_exact : rdn q11EdgeS002G005082E0AtanRatio = q11EdgeS002G005082E0AtanDown := by
  have hBridge1 : q11EdgeS002G005082E0AtanRatio = N3.frac (30077705010000000000) (481150443751579851089) := rfl
  have hInt2 : 0 < (481150443751579851089 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68732735934 : Int) * 481150443751579851089 ≤ (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407192157544720667874 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 < ((68732735934 : Int)+1) * 481150443751579851089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73958286206859183214 rfl
  have hBridge5 : (rdn q11EdgeS002G005082E0AtanRatio) = N3.frac (68732735934) 1099511627776 := root129_rdn_cert (68732735934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68732735934 : Int) * 549755813888 = (34366367967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082E0AtanRatio) = q11EdgeS002G005082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082E0AtanUp_exact : rup q11EdgeS002G005082E0AtanRatio = q11EdgeS002G005082E0AtanUp := by
  have hBridge1 : q11EdgeS002G005082E0AtanRatio = N3.frac (30077705010000000000) (481150443751579851089) := rfl
  have hInt2 : 0 < (481150443751579851089 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68732735935 : Int)-1) * 481150443751579851089 < (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407192157544720667873 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 ≤ (68732735935 : Int) * 481150443751579851089 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73958286206859183215 rfl
  have hBridge5 : (rup q11EdgeS002G005082E0AtanRatio) = N3.frac (68732735935) 1099511627776 := root129_rup_cert (68732735935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082E0AtanUp = N3.frac (68732735935) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68732735935 : Int) * 1099511627776 = (68732735935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082E0AtanRatio) = q11EdgeS002G005082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082E0AtanH0 : Rat := ((969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G005082E0AtanH1 : Rat := ((3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G005082E0AtanH2 : Rat := ((2119822373872786113322457934140244011143847264657545659112082259639636893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G005082E0AtanH3 : Rat := ((1001738237401640641630121883790654486372115132295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G005082E0AtanH4 : Rat := ((3313916578715041037024183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G005082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082E0AtanP1 : Rat := ((1181047247243243713089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G005082E0AtanP2 : Rat := ((1394872600220843644446810135923323749921921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G005082E0AtanP3 : Rat := ((1647410444745852968855178238451286330758791316330754337875723969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G005082E0AtanP4 : Rat := ((1945669570846857497094767147295989092777203025142022542795414270108548109853596330241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G005082E0AtanP5 : Rat := ((2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G005082E0AtanP6 : Rat := ((2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G005082E0AtanH6_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 6 0 = q11EdgeS002G005082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082E0AtanH5_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 5 1 = q11EdgeS002G005082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1181047247243243713089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH6)) = q11EdgeS002G005082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E0AtanDown ^ 2) 5 0 q11EdgeS002G005082E0AtanH6 q11EdgeS002G005082E0AtanH5 q11EdgeS002G005082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f203aa8cdc03420c : q11EdgeS002G005082E0AtanH4 = N3.frac (3313916578715041037024183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanH4_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 4 2 = q11EdgeS002G005082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH4 = N3.frac (3313916578715041037024183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f203aa8cdc03420c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1181047247243243713089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1181047247243243713089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH5) = N3.frac (-1181047247243243713089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1181047247243243713089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313916578715041037024183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH5)) = N3.frac (3313916578715041037024183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313916578715041037024183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313916578715041037024183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH5)) = q11EdgeS002G005082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E0AtanDown ^ 2) 4 1 q11EdgeS002G005082E0AtanH5 q11EdgeS002G005082E0AtanH4 q11EdgeS002G005082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe0d2f95d07d4f2f : q11EdgeS002G005082E0AtanH3 = N3.frac (1001738237401640641630121883790654486372115132295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanH3_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 3 3 = q11EdgeS002G005082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH3 = N3.frac (1001738237401640641630121883790654486372115132295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe0d2f95d07d4f2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E0AtanH4 = N3.frac (3313916578715041037024183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f203aa8cdc03420c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1181047247243243713089 : Int) * (3313916578715041037024183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-434876894765016376415919814541441377334070143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH4) = N3.frac (-434876894765016376415919814541441377334070143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-434876894765016376415919814541441377334070143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001738237401640641630121883790654486372115132295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH4)) = N3.frac (1001738237401640641630121883790654486372115132295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001738237401640641630121883790654486372115132295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001738237401640641630121883790654486372115132295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH4)) = q11EdgeS002G005082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E0AtanDown ^ 2) 3 2 q11EdgeS002G005082E0AtanH4 q11EdgeS002G005082E0AtanH3 q11EdgeS002G005082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9382cb57c4992420 : q11EdgeS002G005082E0AtanH2 = N3.frac (2119822373872786113322457934140244011143847264657545659112082259639636893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanH2_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 2 4 = q11EdgeS002G005082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH2 = N3.frac (2119822373872786113322457934140244011143847264657545659112082259639636893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9382cb57c4992420
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E0AtanH3 = N3.frac (1001738237401640641630121883790654486372115132295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe0d2f95d07d4f2f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1181047247243243713089 : Int) * (1001738237401640641630121883790654486372115132295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1183100187741506641489374288215965642218859754186679975595040258109255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH3) = N3.frac (-1183100187741506641489374288215965642218859754186679975595040258109255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1183100187741506641489374288215965642218859754186679975595040258109255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2119822373872786113322457934140244011143847264657545659112082259639636893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH3)) = N3.frac (2119822373872786113322457934140244011143847264657545659112082259639636893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2119822373872786113322457934140244011143847264657545659112082259639636893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2119822373872786113322457934140244011143847264657545659112082259639636893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH3)) = q11EdgeS002G005082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E0AtanDown ^ 2) 2 3 q11EdgeS002G005082E0AtanH3 q11EdgeS002G005082E0AtanH2 q11EdgeS002G005082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54ffa38a1536b6df : q11EdgeS002G005082E0AtanH1 = N3.frac (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanH1_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 1 5 = q11EdgeS002G005082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH1 = N3.frac (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54ffa38a1536b6df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E0AtanH2 = N3.frac (2119822373872786113322457934140244011143847264657545659112082259639636893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9382cb57c4992420
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1181047247243243713089 : Int) * (2119822373872786113322457934140244011143847264657545659112082259639636893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2503610379307092232669273841523713899541959305047399201223122703328909100214434211933031392477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH2) = N3.frac (-2503610379307092232669273841523713899541959305047399201223122703328909100214434211933031392477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2503610379307092232669273841523713899541959305047399201223122703328909100214434211933031392477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH2)) = N3.frac (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH2)) = q11EdgeS002G005082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E0AtanDown ^ 2) 1 4 q11EdgeS002G005082E0AtanH2 q11EdgeS002G005082E0AtanH1 q11EdgeS002G005082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52e64c9445af188f : q11EdgeS002G005082E0AtanH0 = N3.frac (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanH0_exact : hsum (-q11EdgeS002G005082E0AtanDown ^ 2) 0 6 = q11EdgeS002G005082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge8 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (-1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E0AtanH0 = N3.frac (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52e64c9445af188f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E0AtanH1 = N3.frac (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54ffa38a1536b6df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1181047247243243713089 : Int) * (3204813422102509901903880291269481843153097720160292632199498674903898407174148149547171231879529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1261678690034122995994499015448956219465935818318305670972617232297470887349557423465034490598449581835173947429485027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH1) = N3.frac (-1261678690034122995994499015448956219465935818318305670972617232297470887349557423465034490598449581835173947429485027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1261678690034122995994499015448956219465935818318305670972617232297470887349557423465034490598449581835173947429485027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH1)) = N3.frac (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082E0AtanDown ^ 2)) * q11EdgeS002G005082E0AtanH1)) = q11EdgeS002G005082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E0AtanDown ^ 2) 0 5 q11EdgeS002G005082E0AtanH1 q11EdgeS002G005082E0AtanH0 q11EdgeS002G005082E0AtanH1_exact hBridge33
theorem q11EdgeS002G005082E0AtanP0_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32ecaa68ae5d6dbb : q11EdgeS002G005082E0AtanP1 = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanP1_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP1 = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32ecaa68ae5d6dbb
  have hBridge2 : q11EdgeS002G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge10 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1181047247243243713089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0AtanP0 * (q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1181047247243243713089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1181047247243243713089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E0AtanP0 * (q11EdgeS002G005082E0AtanDown ^ 2)) = q11EdgeS002G005082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0AtanDown ^ 2) 0 q11EdgeS002G005082E0AtanP0 q11EdgeS002G005082E0AtanP1 q11EdgeS002G005082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fafc089a58aa9c6f : q11EdgeS002G005082E0AtanP2 = N3.frac (1394872600220843644446810135923323749921921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanP2_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP2 = N3.frac (1394872600220843644446810135923323749921921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fafc089a58aa9c6f
  have hBridge2 : q11EdgeS002G005082E0AtanP1 = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32ecaa68ae5d6dbb
  have hBridge3 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge10 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1181047247243243713089 : Int) * (1181047247243243713089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1394872600220843644446810135923323749921921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0AtanP1 * (q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (1394872600220843644446810135923323749921921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1394872600220843644446810135923323749921921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1394872600220843644446810135923323749921921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E0AtanP1 * (q11EdgeS002G005082E0AtanDown ^ 2)) = q11EdgeS002G005082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0AtanDown ^ 2) 1 q11EdgeS002G005082E0AtanP1 q11EdgeS002G005082E0AtanP2 q11EdgeS002G005082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_645071521934a4c1 : q11EdgeS002G005082E0AtanP3 = N3.frac (1647410444745852968855178238451286330758791316330754337875723969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanP3_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP3 = N3.frac (1647410444745852968855178238451286330758791316330754337875723969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_645071521934a4c1
  have hBridge2 : q11EdgeS002G005082E0AtanP2 = N3.frac (1394872600220843644446810135923323749921921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fafc089a58aa9c6f
  have hBridge3 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge10 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1394872600220843644446810135923323749921921 : Int) * (1181047247243243713089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1647410444745852968855178238451286330758791316330754337875723969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0AtanP2 * (q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (1647410444745852968855178238451286330758791316330754337875723969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1647410444745852968855178238451286330758791316330754337875723969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1647410444745852968855178238451286330758791316330754337875723969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E0AtanP2 * (q11EdgeS002G005082E0AtanDown ^ 2)) = q11EdgeS002G005082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0AtanDown ^ 2) 2 q11EdgeS002G005082E0AtanP2 q11EdgeS002G005082E0AtanP3 q11EdgeS002G005082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ac74a600a57bb48 : q11EdgeS002G005082E0AtanP4 = N3.frac (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanP4_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP4 = N3.frac (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ac74a600a57bb48
  have hBridge2 : q11EdgeS002G005082E0AtanP3 = N3.frac (1647410444745852968855178238451286330758791316330754337875723969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_645071521934a4c1
  have hBridge3 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge10 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1647410444745852968855178238451286330758791316330754337875723969 : Int) * (1181047247243243713089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0AtanP3 * (q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E0AtanP3 * (q11EdgeS002G005082E0AtanDown ^ 2)) = q11EdgeS002G005082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0AtanDown ^ 2) 3 q11EdgeS002G005082E0AtanP3 q11EdgeS002G005082E0AtanP4 q11EdgeS002G005082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2f3c9e8bc6fb0bd : q11EdgeS002G005082E0AtanP5 = N3.frac (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanP5_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP5 = N3.frac (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c2f3c9e8bc6fb0bd
  have hBridge2 : q11EdgeS002G005082E0AtanP4 = N3.frac (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ac74a600a57bb48
  have hBridge3 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge10 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1945669570846857497094767147295989092777203025142022542795414270108548109853596330241 : Int) * (1181047247243243713089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0AtanP4 * (q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E0AtanP4 * (q11EdgeS002G005082E0AtanDown ^ 2)) = q11EdgeS002G005082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0AtanDown ^ 2) 4 q11EdgeS002G005082E0AtanP4 q11EdgeS002G005082E0AtanP5 q11EdgeS002G005082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0863a0b57ce2f21c : q11EdgeS002G005082E0AtanP6 = N3.frac (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanP6_exact : (q11EdgeS002G005082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G005082E0AtanP6 = N3.frac (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0863a0b57ce2f21c
  have hBridge2 : q11EdgeS002G005082E0AtanP5 = N3.frac (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c2f3c9e8bc6fb0bd
  have hBridge3 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34366367967 : Int) * (34366367967 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1181047247243243713089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E0AtanDown ^ 2) = (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanDown) := pow_two q11EdgeS002G005082E0AtanDown
  have hBridge10 : (q11EdgeS002G005082E0AtanDown ^ 2) = N3.frac (1181047247243243713089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2297927690693624396402156001200559603186671790248028883028012692813113109052823544200017336074965098224449 : Int) * (1181047247243243713089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E0AtanP5 * (q11EdgeS002G005082E0AtanDown ^ 2)) = N3.frac (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E0AtanP5 * (q11EdgeS002G005082E0AtanDown ^ 2)) = q11EdgeS002G005082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E0AtanDown ^ 2) 5 q11EdgeS002G005082E0AtanP5 q11EdgeS002G005082E0AtanP6 q11EdgeS002G005082E0AtanP5_exact hBridge19
def q11EdgeS002G005082E0AtanSeries : QI := ⟨((130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Rat) / (5005 * 2 ^ 507)), ((130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G005082E0AtanShifted : QI := ⟨((130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Rat) / (5005 * 2 ^ 507)), ((130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G005082E0AtanPositive : QI := ⟨((60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G005082E0AtanValue : QI := ⟨((1658465411199 : Rat) / 1099511627776), ((1658465411201 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b6dcab8cf5d589b0 : q11EdgeS002G005082E0AtanSeries.lo = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6ab8d21a00a2349 : q11EdgeS002G005082E0AtanSeries.hi = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanSeries_exact : atser q11EdgeS002G005082E0AtanRatio = q11EdgeS002G005082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082E0AtanRatio q11EdgeS002G005082E0AtanDown q11EdgeS002G005082E0AtanUp q11EdgeS002G005082E0AtanH0 q11EdgeS002G005082E0AtanP6 q11EdgeS002G005082E0AtanSeries
    q11EdgeS002G005082E0AtanDown_exact q11EdgeS002G005082E0AtanUp_exact q11EdgeS002G005082E0AtanH0_exact q11EdgeS002G005082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0AtanDown = N3.frac (34366367967) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082E0AtanUp = N3.frac (68732735935) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082E0AtanH0 = N3.frac (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_52e64c9445af188f
  have hBridge7 : q11EdgeS002G005082E0AtanP6 = N3.frac (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0863a0b57ce2f21c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34366367967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34366367967 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (34366367967 : Int) * (969603753989125844794561049052089687937698839805950300227273332248317113562341712041782486029765871807640139733730461213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (33321759391774842898879616531969650765953159700000274893724599065131913341186761470220651793474970865399912484008678431642579163971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanH0) = N3.frac (33321759391774842898879616531969650765953159700000274893724599065131913341186761470220651793474970865399912484008678431642579163971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34366367967 : Int) * (2713961173457729077717151358162426452420079604628778442532620940499034983946931201849563070854344441804114979290099575881112961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) = N3.frac (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) / (13 : Rat)) = N3.frac (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((33321759391774842898879616531969650765953159700000274893724599065131913341186761470220651793474970865399912484008678431642579163971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanH0) - ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) / (13 : Rat))) = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((33321759391774842898879616531969650765953159700000274893724599065131913341186761470220651793474970865399912484008678431642579163971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (93268988335199431205023163921643756417442873352104476393793214642119448866726175683195635471154894147601432713060146464800966263218920287 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (130921489672034361100568834243095841577564792941354245647696709038855835065499844697499615432893022713116478806121755599395671456786383250436654228648061407 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanH0) + ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) / (13 : Rat))) = N3.frac (130921489672034361100568834243095841577564792941354245647696709038855835065499844697499615432893022713116478806121755599395671456786383250436654228648061407) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68732735935 : Int) * 549755813888 - (34366367967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G005082E0AtanUp - q11EdgeS002G005082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((130921489672034361100568834243095841577564792941354245647696709038855835065499844697499615432893022713116478806121755599395671456786383250436654228648061407 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanH0) + ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G005082E0AtanUp - q11EdgeS002G005082E0AtanDown)) = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082E0AtanSeries.lo = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6dcab8cf5d589b0
  have hBridge52 : q11EdgeS002G005082E0AtanSeries.hi = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ab8d21a00a2349
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanH0) - ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) / (13 : Rat))) = q11EdgeS002G005082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanH0) + ((q11EdgeS002G005082E0AtanDown * q11EdgeS002G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G005082E0AtanUp - q11EdgeS002G005082E0AtanDown)) = q11EdgeS002G005082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b9b1dccdce6958a : q11EdgeS002G005082E0AtanShifted.lo = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f530ec49b9f58db : q11EdgeS002G005082E0AtanShifted.hi = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanShifted_exact : atanS q11EdgeS002G005082E0AtanReduced = q11EdgeS002G005082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082E0AtanReduced q11EdgeS002G005082E0AtanRatio q11EdgeS002G005082E0AtanIndex q11EdgeS002G005082E0AtanSeries q11EdgeS002G005082E0AtanShifted
    q11EdgeS002G005082E0AtanIndex_exact q11EdgeS002G005082E0AtanRatio_exact q11EdgeS002G005082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0AtanSeries.lo = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6dcab8cf5d589b0
  have hBridge5 : q11EdgeS002G005082E0AtanSeries.hi = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ab8d21a00a2349
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082E0AtanSeries.lo) = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082E0AtanSeries.hi) = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082E0AtanShifted.lo = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b9b1dccdce6958a
  have hBridge17 : q11EdgeS002G005082E0AtanShifted.hi = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f530ec49b9f58db
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082E0AtanSeries.lo) = q11EdgeS002G005082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082E0AtanSeries.hi) = q11EdgeS002G005082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9b9ed86636c6f341 : q11EdgeS002G005082E0AtanPositive.lo = N3.frac (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2caa8f4484d56790 : q11EdgeS002G005082E0AtanPositive.hi = N3.frac (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E0AtanPositive_exact : atanP q11EdgeS002G005082E0AtanMagnitude = q11EdgeS002G005082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082E0AtanMagnitude q11EdgeS002G005082E0AtanReduced q11EdgeS002G005082E0AtanShifted q11EdgeS002G005082E0AtanPositive
    q11EdgeS002G005082E0AtanReduced_exact q11EdgeS002G005082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0AtanMagnitude = N3.frac (481150443751579851089) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (481150443751579851089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451072738741579851088 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082E0AtanShifted.lo = N3.frac (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b9b1dccdce6958a
  have hBridge24 : q11EdgeS002G005082E0AtanShifted.hi = N3.frac (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f530ec49b9f58db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (130921489673941630570091727445984622599917673478496791265865432257856089042907679847987033270869357191367550255786664509339841396677950281476063148076526047 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082E0AtanShifted.hi) = N3.frac (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (130921489672034289283447816139533813709728573275661804216684227918409011844724570265523988053737746652477166016853261946292482400473605353692631550079440417 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082E0AtanShifted.lo) = N3.frac (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082E0AtanPositive.lo = N3.frac (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b9ed86636c6f341
  have hBridge46 : q11EdgeS002G005082E0AtanPositive.hi = N3.frac (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2caa8f4484d56790
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082E0AtanShifted.hi) = q11EdgeS002G005082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082E0AtanShifted.lo) = q11EdgeS002G005082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082E0AtanValue_exact : atanI q11EdgeS002G005082E0AtanArgument = q11EdgeS002G005082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082E0AtanArgument q11EdgeS002G005082E0AtanMagnitude q11EdgeS002G005082E0AtanPositive q11EdgeS002G005082E0AtanValue
    q11EdgeS002G005082E0AtanMagnitude_exact q11EdgeS002G005082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0AtanArgument = N3.frac (481150443751579851089) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (481150443751579851089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481150443751579851089 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082E0AtanPositive.lo = N3.frac (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b9ed86636c6f341
  have hBridge10 : q11EdgeS002G005082E0AtanPositive.hi = N3.frac (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2caa8f4484d56790
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1658465411199 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17961707434608329259301958010895342419470121814711673380836201487239636094905942510491170395322866792438565276680149523703972631153939554308051792410291749133473697234944 rfl
  have hInt13 : (60332116032418063259621883597170190644731341341922325288356298844698259896109366939771720703163213931572465652837058131453270007702203389459839417775341445246083359733469 : Int) * 1099511627776 < ((1658465411199 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22036632390880416002944170974998538822825516467626068980892004805048326920243950426986287642009043135638065226392209254130823191629645387664382974642508250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G005082E0AtanPositive.lo) = N3.frac (1658465411199) 1099511627776 := root129_rdn_cert (1658465411199 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1658465411201 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17963213768691301487818787072080226259107658669593092982099522471916172875202770855587344068131258148506277597639496328440435392924237557970381791219463023354471207927807 rfl
  have hInt17 : (60332116032454442907775746285266498981527440994016463484415746174054114356479544942944568088450976841902140850413041918212323795368557480097812369934552903853345435912483 : Int) * 1099511627776 ≤ (1658465411201 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22035126056797443774427341913813654983187979612744649379628683820371790139947122081890113969200651779570352905432862449394360429859347384002052975833336976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G005082E0AtanPositive.hi) = N3.frac (1658465411201) 1099511627776 := root129_rup_cert (1658465411201 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082E0AtanValue.lo = N3.frac (1658465411199) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G005082E0AtanValue.hi = N3.frac (1658465411201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658465411199 : Int) * 1099511627776 = (1658465411199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082E0AtanPositive.lo) = q11EdgeS002G005082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658465411201 : Int) * 1099511627776 = (1658465411201 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082E0AtanPositive.hi) = q11EdgeS002G005082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082E0 : EV := ⟨⟨((-79540000127 : Rat) / 1099511627776), ((-39769999909 : Rat) / 549755813888)⟩, ⟨((1925265048859 : Rat) / 2199023255552), ((481316262279 : Rat) / 549755813888)⟩, ⟨((1658465411199 : Rat) / 1099511627776), ((1658465411201 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082E0AtU_exact : edge q11EdgeS002G005082E0U q11EdgeS002G005082Y = q11EdgeS002G005082E0 := by
  refine q11Edge082_exact q11EdgeS002G005082E0U q11EdgeS002G005082Y q11EdgeS002G005082E0LogArgument q11EdgeS002G005082E0AtanArgument q11EdgeS002G005082E0LogValue q11EdgeS002G005082E0AtanValue q11EdgeS002G005082E0
    q11EdgeS002G005082E0LogArgument_exact q11EdgeS002G005082E0AtanArgument_exact q11EdgeS002G005082E0LogValue_exact q11EdgeS002G005082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E0U = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (200862558245140805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200862558245140804999 rfl
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (481150443751579851089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481150443751579851089 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082E0LogValue.lo = N3.frac (1925265048859) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082E0LogValue.hi = N3.frac (481316262279) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1925265048859 : Int) * (2199023255552 : Int) = (1925265048859 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) = N3.frac (1925265048859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481316262279 : Int) * (549755813888 : Int) = (481316262279 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) = N3.frac (481316262279) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082E0AtanValue.lo = N3.frac (1658465411199) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G005082E0AtanValue.hi = N3.frac (1658465411201) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1925265048859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273758206693 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) - (1 : Rat)) = N3.frac (-273758206693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481150443751579851089 : Int) * (-273758206693 : Int) * (441701436750732753095737999360000 : Int) = (-131718882630973667219716623138677 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) - (1 : Rat))) = N3.frac (-131718882630973667219716623138677) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (1658465411199 : Int) * (345079247461509963356045312 : Int) = (77941927198956050635921875 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.lo) = N3.frac (77941927198956050635921875) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131718882630973667219716623138677 : Int) * 345079247461509963356045312 + (77941927198956050635921875 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (-31953215816309922405736623138677 : Int) * 441701436750732753095737999360000 * 345079247461509963356045312 := rfl
  have hBridge57 : ((q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.lo)) = N3.frac (-31953215816309922405736623138677) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481316262279 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68439551609 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) - (1 : Rat)) = N3.frac (-68439551609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8494258399052552944148807680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481150443751579851089 : Int) * (-68439551609 : Int) * (8494258399052552944148807680000 : Int) = (-2533055432833038522606934642477 : Int) * 200862558245140805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2533055432833038522606934642477) (8494258399052552944148807680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1658465411201 : Int) * (345079247461509963356045312 : Int) = (77941927199050043464078125 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.hi) = N3.frac (77941927199050043464078125) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8494258399052552944148807680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110425359187683188273934499840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2533055432833038522606934642477 : Int) * 345079247461509963356045312 + (77941927199050043464078125 : Int) * 8494258399052552944148807680000) * (110425359187683188273934499840000 : Int) = (-7988303923133486885385150352201 : Int) * 8494258399052552944148807680000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.hi)) = N3.frac (-7988303923133486885385150352201) (110425359187683188273934499840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-79540000127 : Int) * 441701436750732753095737999360000 ≤ (-31953215816309922405736623138677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380614254546331684708911465627648 rfl
  have hInt80 : (-31953215816309922405736623138677 : Int) * 1099511627776 < ((-79540000127 : Int)+1) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61087182204401068386826533732351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.lo))) = N3.frac (-79540000127) 1099511627776 := root129_rdn_cert (-79540000127 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110425359187683188273934499840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-79539999818 : Int)-1) * 110425359187683188273934499840000 < (-7988303923133486885385150352201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107423834453518031244434314625023 rfl
  have hInt84 : (-7988303923133486885385150352201 : Int) * 1099511627776 ≤ (-79539999818 : Int) * 110425359187683188273934499840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3001524734165157029500185214976 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.hi))) = N3.frac (-79539999818) 1099511627776 := root129_rup_cert (-79539999818 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082E0.g.lo = N3.frac (-79540000127) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-79540000127 : Int) * 1099511627776 = (-79540000127 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.lo))) = q11EdgeS002G005082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082E0.g.hi = N3.frac (-39769999909) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-79539999818 : Int) * 549755813888 = (-39769999909 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E0AtanValue.hi))) = q11EdgeS002G005082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082E0.l.lo = N3.frac (1925265048859) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1925265048859 : Int) * 2199023255552 = (1925265048859 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.lo) = q11EdgeS002G005082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082E0.l.hi = N3.frac (481316262279) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481316262279 : Int) * 549755813888 = (481316262279 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E0LogValue.hi) = q11EdgeS002G005082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082E0.a.lo = N3.frac (1658465411199) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658465411199 : Int) * 1099511627776 = (1658465411199 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G005082E0AtanValue.lo = q11EdgeS002G005082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082E0.a.hi = N3.frac (1658465411201) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658465411201 : Int) * 1099511627776 = (1658465411201 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082E0AtanValue.hi = q11EdgeS002G005082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082E0_exact : edge (q11EdgeS002G005082X) q11EdgeS002G005082Y = q11EdgeS002G005082E0 := by
  rw [q11EdgeS002G005082E0U_exact]
  exact q11EdgeS002G005082E0AtU_exact

end Li2Lean.P0.Q11Data
end
