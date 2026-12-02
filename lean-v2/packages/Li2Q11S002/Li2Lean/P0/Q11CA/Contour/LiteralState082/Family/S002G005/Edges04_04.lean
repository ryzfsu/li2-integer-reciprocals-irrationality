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
def q11EdgeS002G005082P04U : Rat := ((330503525067724247339 : Rat) / 200862558245140805000)
def q11EdgeS002G005082P04LogArgument : Rat := ((110137248420860409051709313627634048580921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082P04AtanArgument : Rat := ((330503525067724247339 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082P04U_exact : q11EdgeS002G005082X - pinnedEdge 4 = q11EdgeS002G005082P04U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (24 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (330503525067724247339 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 4) = N3.frac (330503525067724247339) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P04U = N3.frac (330503525067724247339) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330503525067724247339 : Int) * 200862558245140805000 = (330503525067724247339 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 4) = q11EdgeS002G005082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P04LogArgument_exact : q11EdgeS002G005082P04U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P04LogArgument := by
  have hBridge1 : q11EdgeS002G005082P04U = N3.frac (330503525067724247339) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330503525067724247339 : Int) * (330503525067724247339 : Int) * (40345767304782582385052394276048025000000 : Int) = (109232580082191829951609313627634048580921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082P04U * q11EdgeS002G005082P04U) = N3.frac (109232580082191829951609313627634048580921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04U ^ 2) = (q11EdgeS002G005082P04U * q11EdgeS002G005082P04U) := pow_two q11EdgeS002G005082P04U
  have hBridge8 : (q11EdgeS002G005082P04U ^ 2) = N3.frac (109232580082191829951609313627634048580921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109232580082191829951609313627634048580921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (110137248420860409051709313627634048580921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P04U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (110137248420860409051709313627634048580921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P04LogArgument = N3.frac (110137248420860409051709313627634048580921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110137248420860409051709313627634048580921 : Int) * 40345767304782582385052394276048025000000 = (110137248420860409051709313627634048580921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P04U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P04AtanArgument_exact : q11EdgeS002G005082P04U / q11EdgeS002G005082Y = q11EdgeS002G005082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P04U = N3.frac (330503525067724247339) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (330503525067724247339 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (330503525067724247339 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P04U / q11EdgeS002G005082Y) = N3.frac (330503525067724247339) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P04AtanArgument = N3.frac (330503525067724247339) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330503525067724247339 : Int) * 30077705010000000000 = (330503525067724247339 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P04U / q11EdgeS002G005082Y) = q11EdgeS002G005082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P04LogK : Int := 2
def q11EdgeS002G005082P04LogDown : Rat := ((187592765889 : Rat) / 274877906944)
def q11EdgeS002G005082P04LogUp : Rat := ((750371063557 : Rat) / 1099511627776)
def q11EdgeS002G005082P04LogY : Rat := ((-87285141055 : Rat) / 462470672833)
theorem q11EdgeS002G005082P04LogK_exact : logRed q11EdgeS002G005082P04LogArgument = q11EdgeS002G005082P04LogK := by
  have hBridge1 : q11EdgeS002G005082P04LogArgument = N3.frac (110137248420860409051709313627634048580921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15050329656738451337185838756746781462519 : Int) * 110137248420860409051709313627634048580921 + (41084902009623042988074685045632269460516 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P04LogArgument.num = (110137248420860409051709313627634048580921 : Int) ∧ q11EdgeS002G005082P04LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-15050329656738451337185838756746781462519) (41084902009623042988074685045632269460516) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 110137248420860409051709313627634048580921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110137248420860409051709313627634048580921 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110137248420860409051709313627634048580921 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110137248420860409051709313627634048580921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (110137248420860409051709313627634048580921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P04LogArgument / pow2z (2 : Int)) = N3.frac (110137248420860409051709313627634048580921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161383069219130329540209577104192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161383069219130329540209577104192099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (110137248420860409051709313627634048580921 : Int) * 3 ≤ (4 : Int) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315120531613940091005710367533866254257237 rfl
  have hBridge42 : (q11EdgeS002G005082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161383069219130329540209577104192100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161383069219130329540209577104192099999999 rfl
  have hInt45 : (2 : Int) * 161383069219130329540209577104192100000000 ≤ (110137248420860409051709313627634048580921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7645606824320568074708786674517945742763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110137248420860409051709313627634048580921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G005082P04LogDown_exact : rdn (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK) = q11EdgeS002G005082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogArgument = N3.frac (110137248420860409051709313627634048580921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110137248420860409051709313627634048580921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (110137248420860409051709313627634048580921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK) = N3.frac (110137248420860409051709313627634048580921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161383069219130329540209577104192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750371063556 : Int) * 161383069219130329540209577104192100000000 ≤ (110137248420860409051709313627634048580921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99522072454287143089999587716403967261696 rfl
  have hInt18 : (110137248420860409051709313627634048580921 : Int) * 1099511627776 < ((750371063556 : Int)+1) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61860996764843186450209989387788132738303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK)) = N3.frac (750371063556) 1099511627776 := root129_rdn_cert (750371063556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P04LogDown = N3.frac (187592765889) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750371063556 : Int) * 274877906944 = (187592765889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK)) = q11EdgeS002G005082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P04LogUp_exact : rup (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK) = q11EdgeS002G005082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogArgument = N3.frac (110137248420860409051709313627634048580921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161383069219130329540209577104192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110137248420860409051709313627634048580921 : Int) * 1 * (161383069219130329540209577104192100000000 : Int) = (110137248420860409051709313627634048580921 : Int) * 40345767304782582385052394276048025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK) = N3.frac (110137248420860409051709313627634048580921) (161383069219130329540209577104192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161383069219130329540209577104192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750371063557 : Int)-1) * 161383069219130329540209577104192100000000 < (110137248420860409051709313627634048580921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99522072454287143089999587716403967261695 rfl
  have hInt18 : (110137248420860409051709313627634048580921 : Int) * 1099511627776 ≤ (750371063557 : Int) * 161383069219130329540209577104192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61860996764843186450209989387788132738304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK)) = N3.frac (750371063557) 1099511627776 := root129_rup_cert (750371063557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P04LogUp = N3.frac (750371063557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750371063557 : Int) * 1099511627776 = (750371063557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P04LogArgument / pow2z q11EdgeS002G005082P04LogK)) = q11EdgeS002G005082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P04LogY_exact : logCoordinate q11EdgeS002G005082P04LogDown = q11EdgeS002G005082P04LogY := by
  have hBridge1 : q11EdgeS002G005082P04LogDown = N3.frac (187592765889) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187592765889 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-87285141055 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P04LogDown - (1 : Rat)) = N3.frac (-87285141055) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((187592765889 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (462470672833 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P04LogDown + (1 : Rat)) = N3.frac (462470672833) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-87285141055 : Int) * 274877906944 * (462470672833 : Int) = (-87285141055 : Int) * 274877906944 * (462470672833 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P04LogDown - (1 : Rat)) / (q11EdgeS002G005082P04LogDown + (1 : Rat))) = N3.frac (-87285141055) (462470672833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P04LogDown = ((q11EdgeS002G005082P04LogDown - (1 : Rat)) / (q11EdgeS002G005082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P04LogDown = N3.frac (-87285141055) (462470672833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt23 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-87285141055 : Int) * 462470672833 = (-87285141055 : Int) * 462470672833 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P04LogDown = q11EdgeS002G005082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P04LogH0 : Rat := ((44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276 : Rat) / 44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451)
def q11EdgeS002G005082P04LogH1 : Rat := ((70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233 : Rat) / 207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059)
def q11EdgeS002G005082P04LogH2 : Rat := ((993938347537756761701865739377119907588453143339781985563681925103498656 : Rat) / 4842954448708231003559591999388472601643411249911599284112941580387532655)
def q11EdgeS002G005082P04LogH3 : Rat := ((4657810420303544193731787552927906656832242346479 : Rat) / 31700785592248184890622580165965453078137246422453)
def q11EdgeS002G005082P04LogH4 : Rat := ((2421238618177606185322004 : Rat) / 21174033199830164700343011)
def q11EdgeS002G005082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P04LogP1 : Rat := ((7618695848991246513025 : Rat) / 213879123230607724245889)
def q11EdgeS002G005082P04LogP2 : Rat := ((58044526439436450491238660489984221494650625 : Rat) / 45744279353893484690653073832561981353733400321)
def q11EdgeS002G005082P04LogP3 : Rat := ((442223592640797143250736343447647804410575768391946685721886890625 : Rat) / 9783746361026729300120387877552469902309921716993129866894831475530369)
def q11EdgeS002G005082P04LogP4 : Rat := ((3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625 : Rat) / 2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041)
def q11EdgeS002G005082P04LogP5 : Rat := ((25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625 : Rat) / 447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449)
def q11EdgeS002G005082P04LogP6 : Rat := ((195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625 : Rat) / 95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161)
theorem q11EdgeS002G005082P04LogH6_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 6 0 = q11EdgeS002G005082P04LogH6 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P04LogH5_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 5 1 = q11EdgeS002G005082P04LogH5 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7618695848991246513025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 213879123230607724245889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH6)) = q11EdgeS002G005082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 5 0 q11EdgeS002G005082P04LogH6 q11EdgeS002G005082P04LogH5 q11EdgeS002G005082P04LogH6_exact hBridge32
theorem q11EdgeS002G005082P04LogH4_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 4 2 = q11EdgeS002G005082P04LogH4 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH4 = N3.frac (2421238618177606185322004) (21174033199830164700343011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2352670355536684966704779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7618695848991246513025 : Int) * (1 : Int) * (2352670355536684966704779 : Int) = (7618695848991246513025 : Int) * 213879123230607724245889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH5) = N3.frac (7618695848991246513025) (2352670355536684966704779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2352670355536684966704779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21174033199830164700343011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2352670355536684966704779 + (7618695848991246513025 : Int) * 9) * (21174033199830164700343011 : Int) = (2421238618177606185322004 : Int) * 9 * 2352670355536684966704779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH5)) = N3.frac (2421238618177606185322004) (21174033199830164700343011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21174033199830164700343011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21174033199830164700343011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2421238618177606185322004 : Int) * 21174033199830164700343011 = (2421238618177606185322004 : Int) * 21174033199830164700343011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH5)) = q11EdgeS002G005082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 4 1 q11EdgeS002G005082P04LogH5 q11EdgeS002G005082P04LogH4 q11EdgeS002G005082P04LogH5_exact hBridge32
theorem q11EdgeS002G005082P04LogH3_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 3 3 = q11EdgeS002G005082P04LogH3 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH3 = N3.frac (4657810420303544193731787552927906656832242346479) (31700785592248184890622580165965453078137246422453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P04LogH4 = N3.frac (2421238618177606185322004) (21174033199830164700343011) := rfl
  have hInt19 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21174033199830164700343011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4528683656035454984374654309423636154019606631779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7618695848991246513025 : Int) * (2421238618177606185322004 : Int) * (4528683656035454984374654309423636154019606631779 : Int) = (18446680609727029908161891929181500401805102100 : Int) * 213879123230607724245889 * 21174033199830164700343011 := rfl
  have hBridge23 : ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH4) = N3.frac (18446680609727029908161891929181500401805102100) (4528683656035454984374654309423636154019606631779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4528683656035454984374654309423636154019606631779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31700785592248184890622580165965453078137246422453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4528683656035454984374654309423636154019606631779 + (18446680609727029908161891929181500401805102100 : Int) * 7) * (31700785592248184890622580165965453078137246422453 : Int) = (4657810420303544193731787552927906656832242346479 : Int) * 7 * 4528683656035454984374654309423636154019606631779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH4)) = N3.frac (4657810420303544193731787552927906656832242346479) (31700785592248184890622580165965453078137246422453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31700785592248184890622580165965453078137246422453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31700785592248184890622580165965453078137246422453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4657810420303544193731787552927906656832242346479 : Int) * 31700785592248184890622580165965453078137246422453 = (4657810420303544193731787552927906656832242346479 : Int) * 31700785592248184890622580165965453078137246422453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH4)) = q11EdgeS002G005082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 3 2 q11EdgeS002G005082P04LogH4 q11EdgeS002G005082P04LogH3 q11EdgeS002G005082P04LogH4_exact hBridge32
theorem q11EdgeS002G005082P04LogH2_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 2 4 = q11EdgeS002G005082P04LogH2 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH2 = N3.frac (993938347537756761701865739377119907588453143339781985563681925103498656) (4842954448708231003559591999388472601643411249911599284112941580387532655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P04LogH3 = N3.frac (4657810420303544193731787552927906656832242346479) (31700785592248184890622580165965453078137246422453) := rfl
  have hInt19 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31700785592248184890622580165965453078137246422453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (968590889741646200711918399877694520328682249982319856822588316077506531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7618695848991246513025 : Int) * (4657810420303544193731787552927906656832242346479 : Int) * (968590889741646200711918399877694520328682249982319856822588316077506531 : Int) = (5069491559222112197989467899885077451954178671492425748218721805198425 : Int) * 213879123230607724245889 * 31700785592248184890622580165965453078137246422453 := rfl
  have hBridge23 : ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH3) = N3.frac (5069491559222112197989467899885077451954178671492425748218721805198425) (968590889741646200711918399877694520328682249982319856822588316077506531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (968590889741646200711918399877694520328682249982319856822588316077506531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4842954448708231003559591999388472601643411249911599284112941580387532655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 968590889741646200711918399877694520328682249982319856822588316077506531 + (5069491559222112197989467899885077451954178671492425748218721805198425 : Int) * 5) * (4842954448708231003559591999388472601643411249911599284112941580387532655 : Int) = (993938347537756761701865739377119907588453143339781985563681925103498656 : Int) * 5 * 968590889741646200711918399877694520328682249982319856822588316077506531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH3)) = N3.frac (993938347537756761701865739377119907588453143339781985563681925103498656) (4842954448708231003559591999388472601643411249911599284112941580387532655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4842954448708231003559591999388472601643411249911599284112941580387532655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4842954448708231003559591999388472601643411249911599284112941580387532655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (993938347537756761701865739377119907588453143339781985563681925103498656 : Int) * 4842954448708231003559591999388472601643411249911599284112941580387532655 = (993938347537756761701865739377119907588453143339781985563681925103498656 : Int) * 4842954448708231003559591999388472601643411249911599284112941580387532655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH3)) = q11EdgeS002G005082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 2 3 q11EdgeS002G005082P04LogH3 q11EdgeS002G005082P04LogH2 q11EdgeS002G005082P04LogH3_exact hBridge32
theorem q11EdgeS002G005082P04LogH1_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 1 5 = q11EdgeS002G005082P04LogH1 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH1 = N3.frac (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233) (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P04LogH2 = N3.frac (993938347537756761701865739377119907588453143339781985563681925103498656) (4842954448708231003559591999388472601643411249911599284112941580387532655) := rfl
  have hInt19 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4842954448708231003559591999388472601643411249911599284112941580387532655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7618695848991246513025 : Int) * (993938347537756761701865739377119907588453143339781985563681925103498656 : Int) * (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) = (1514502792507825276954112381402700764987315039953942056345675763666476555615968508597554798880 : Int) * 213879123230607724245889 * 4842954448708231003559591999388472601643411249911599284112941580387532655 := rfl
  have hBridge23 : ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH2) = N3.frac (1514502792507825276954112381402700764987315039953942056345675763666476555615968508597554798880) (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 + (1514502792507825276954112381402700764987315039953942056345675763666476555615968508597554798880 : Int) * 3) * (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) = (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233 : Int) * 3 * 207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH2)) = N3.frac (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233) (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233 : Int) * 207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 = (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233 : Int) * 207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH2)) = q11EdgeS002G005082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 1 4 q11EdgeS002G005082P04LogH2 q11EdgeS002G005082P04LogH1 q11EdgeS002G005082P04LogH2_exact hBridge32
theorem q11EdgeS002G005082P04LogH0_exact : hsum (q11EdgeS002G005082P04LogY ^ 2) 0 6 = q11EdgeS002G005082P04LogH0 := by
  have hBridge1 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt2 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge6 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge8 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P04LogH0 = N3.frac (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276) (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P04LogH1 = N3.frac (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233) (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059) := rfl
  have hInt19 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7618695848991246513025 : Int) * (70568292881540334208010414601573012693712030539847578716152985037156312392592008562273370599233 : Int) * (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) = (537638360046989874324055099740346334575128936294172059133724138352764775612957876312397001354176151257887265989509825 : Int) * 213879123230607724245889 * 207161370267097526793168906660510935786174146499680909979421927820469507510928120161027447401059 := rfl
  have hBridge23 : ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH1) = N3.frac (537638360046989874324055099740346334575128936294172059133724138352764775612957876312397001354176151257887265989509825) (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 + (537638360046989874324055099740346334575128936294172059133724138352764775612957876312397001354176151257887265989509825 : Int) * 1) * (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) = (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276 : Int) * 1 * 44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH1)) = N3.frac (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276) (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276 : Int) * 44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 = (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276 : Int) * 44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P04LogY ^ 2) * q11EdgeS002G005082P04LogH1)) = q11EdgeS002G005082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 0 5 q11EdgeS002G005082P04LogH1 q11EdgeS002G005082P04LogH0 q11EdgeS002G005082P04LogH1_exact hBridge32
theorem q11EdgeS002G005082P04LogP0_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P04LogP0 := by
  have hBridge1 : q11EdgeS002G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P04LogP1_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P04LogP1 := by
  have hBridge1 : q11EdgeS002G005082P04LogP1 = N3.frac (7618695848991246513025) (213879123230607724245889) := rfl
  have hBridge2 : q11EdgeS002G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt4 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge8 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge10 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7618695848991246513025 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 1 * 213879123230607724245889 := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogP0 * (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7618695848991246513025 : Int) * 213879123230607724245889 = (7618695848991246513025 : Int) * 213879123230607724245889 := rfl
  have hBridge19 : (q11EdgeS002G005082P04LogP0 * (q11EdgeS002G005082P04LogY ^ 2)) = q11EdgeS002G005082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 0 q11EdgeS002G005082P04LogP0 q11EdgeS002G005082P04LogP1 q11EdgeS002G005082P04LogP0_exact hBridge19
theorem q11EdgeS002G005082P04LogP2_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P04LogP2 := by
  have hBridge1 : q11EdgeS002G005082P04LogP2 = N3.frac (58044526439436450491238660489984221494650625) (45744279353893484690653073832561981353733400321) := rfl
  have hBridge2 : q11EdgeS002G005082P04LogP1 = N3.frac (7618695848991246513025) (213879123230607724245889) := rfl
  have hBridge3 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt4 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge8 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge10 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge9.trans hBridge8
  have hInt11 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45744279353893484690653073832561981353733400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7618695848991246513025 : Int) * (7618695848991246513025 : Int) * (45744279353893484690653073832561981353733400321 : Int) = (58044526439436450491238660489984221494650625 : Int) * 213879123230607724245889 * 213879123230607724245889 := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogP1 * (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (58044526439436450491238660489984221494650625) (45744279353893484690653073832561981353733400321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45744279353893484690653073832561981353733400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45744279353893484690653073832561981353733400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58044526439436450491238660489984221494650625 : Int) * 45744279353893484690653073832561981353733400321 = (58044526439436450491238660489984221494650625 : Int) * 45744279353893484690653073832561981353733400321 := rfl
  have hBridge19 : (q11EdgeS002G005082P04LogP1 * (q11EdgeS002G005082P04LogY ^ 2)) = q11EdgeS002G005082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 1 q11EdgeS002G005082P04LogP1 q11EdgeS002G005082P04LogP2 q11EdgeS002G005082P04LogP1_exact hBridge19
theorem q11EdgeS002G005082P04LogP3_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P04LogP3 := by
  have hBridge1 : q11EdgeS002G005082P04LogP3 = N3.frac (442223592640797143250736343447647804410575768391946685721886890625) (9783746361026729300120387877552469902309921716993129866894831475530369) := rfl
  have hBridge2 : q11EdgeS002G005082P04LogP2 = N3.frac (58044526439436450491238660489984221494650625) (45744279353893484690653073832561981353733400321) := rfl
  have hBridge3 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt4 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge8 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge10 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge9.trans hBridge8
  have hInt11 : (45744279353893484690653073832561981353733400321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9783746361026729300120387877552469902309921716993129866894831475530369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58044526439436450491238660489984221494650625 : Int) * (7618695848991246513025 : Int) * (9783746361026729300120387877552469902309921716993129866894831475530369 : Int) = (442223592640797143250736343447647804410575768391946685721886890625 : Int) * 45744279353893484690653073832561981353733400321 * 213879123230607724245889 := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogP2 * (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (442223592640797143250736343447647804410575768391946685721886890625) (9783746361026729300120387877552469902309921716993129866894831475530369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9783746361026729300120387877552469902309921716993129866894831475530369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9783746361026729300120387877552469902309921716993129866894831475530369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442223592640797143250736343447647804410575768391946685721886890625 : Int) * 9783746361026729300120387877552469902309921716993129866894831475530369 = (442223592640797143250736343447647804410575768391946685721886890625 : Int) * 9783746361026729300120387877552469902309921716993129866894831475530369 := rfl
  have hBridge19 : (q11EdgeS002G005082P04LogP2 * (q11EdgeS002G005082P04LogY ^ 2)) = q11EdgeS002G005082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 2 q11EdgeS002G005082P04LogP2 q11EdgeS002G005082P04LogP3 q11EdgeS002G005082P04LogP2_exact hBridge19
theorem q11EdgeS002G005082P04LogP4_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P04LogP4 := by
  have hBridge1 : q11EdgeS002G005082P04LogP4 = N3.frac (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625) (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041) := rfl
  have hBridge2 : q11EdgeS002G005082P04LogP3 = N3.frac (442223592640797143250736343447647804410575768391946685721886890625) (9783746361026729300120387877552469902309921716993129866894831475530369) := rfl
  have hBridge3 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt4 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge8 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge10 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge9.trans hBridge8
  have hInt11 : (9783746361026729300120387877552469902309921716993129866894831475530369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442223592640797143250736343447647804410575768391946685721886890625 : Int) * (7618695848991246513025 : Int) * (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 : Int) = (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625 : Int) * 9783746361026729300120387877552469902309921716993129866894831475530369 * 213879123230607724245889 := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogP3 * (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625) (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625 : Int) * 2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 = (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625 : Int) * 2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 := rfl
  have hBridge19 : (q11EdgeS002G005082P04LogP3 * (q11EdgeS002G005082P04LogY ^ 2)) = q11EdgeS002G005082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 3 q11EdgeS002G005082P04LogP3 q11EdgeS002G005082P04LogP4 q11EdgeS002G005082P04LogP3_exact hBridge19
theorem q11EdgeS002G005082P04LogP5_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P04LogP5 := by
  have hBridge1 : q11EdgeS002G005082P04LogP5 = N3.frac (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625) (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449) := rfl
  have hBridge2 : q11EdgeS002G005082P04LogP4 = N3.frac (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625) (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041) := rfl
  have hBridge3 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt4 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge8 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge10 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge9.trans hBridge8
  have hInt11 : (2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3369167049578437144877224422370970146535289386697414296997777700043843560255490812890625 : Int) * (7618695848991246513025 : Int) * (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 : Int) = (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625 : Int) * 2092539093607045725183524309702130664506809560602837474539615432529995025362910304656842903041 * 213879123230607724245889 := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogP4 * (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625) (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625 : Int) * 447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 = (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625 : Int) * 447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 := rfl
  have hBridge19 : (q11EdgeS002G005082P04LogP4 * (q11EdgeS002G005082P04LogY ^ 2)) = q11EdgeS002G005082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 4 q11EdgeS002G005082P04LogP4 q11EdgeS002G005082P04LogP5 q11EdgeS002G005082P04LogP4_exact hBridge19
theorem q11EdgeS002G005082P04LogP6_exact : (q11EdgeS002G005082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P04LogP6 := by
  have hBridge1 : q11EdgeS002G005082P04LogP6 = N3.frac (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625) (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161) := rfl
  have hBridge2 : q11EdgeS002G005082P04LogP5 = N3.frac (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625) (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449) := rfl
  have hBridge3 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hInt4 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge8 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge10 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge9.trans hBridge8
  have hInt11 : (447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25668659015181324315698437292570594021555954796649535626545910571233849221822609994093806312012754751962890625 : Int) * (7618695848991246513025 : Int) * (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 : Int) = (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625 : Int) * 447550426666445524595427303644716987434854735830620372603043091459340773727071226307299342215704907840604133269848449 * 213879123230607724245889 := rfl
  have hBridge15 : (q11EdgeS002G005082P04LogP5 * (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625) (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625 : Int) * 95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 = (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625 : Int) * 95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 := rfl
  have hBridge19 : (q11EdgeS002G005082P04LogP5 * (q11EdgeS002G005082P04LogY ^ 2)) = q11EdgeS002G005082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04LogY ^ 2) 5 q11EdgeS002G005082P04LogP5 q11EdgeS002G005082P04LogP6 q11EdgeS002G005082P04LogP5_exact hBridge19
def q11EdgeS002G005082P04LogPositive : QI := ⟨((1104174448253 : Rat) / 1099511627776), ((552087225007 : Rat) / 549755813888)⟩
theorem q11EdgeS002G005082P04LogPositive_exact : logPos q11EdgeS002G005082P04LogArgument q11EdgeS002G005082P04LogK = q11EdgeS002G005082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P04LogArgument q11EdgeS002G005082P04LogK q11EdgeS002G005082P04LogDown q11EdgeS002G005082P04LogUp q11EdgeS002G005082P04LogY q11EdgeS002G005082P04LogH0 q11EdgeS002G005082P04LogP6 q11EdgeS002G005082P04LogPositive
    q11EdgeS002G005082P04LogDown_exact q11EdgeS002G005082P04LogUp_exact q11EdgeS002G005082P04LogY_exact q11EdgeS002G005082P04LogH0_exact q11EdgeS002G005082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04LogDown = N3.frac (187592765889) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082P04LogUp = N3.frac (750371063557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P04LogY = N3.frac (-87285141055) (462470672833) := rfl
  have hBridge7 : q11EdgeS002G005082P04LogH0 = N3.frac (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276) (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451) := rfl
  have hBridge8 : q11EdgeS002G005082P04LogP6 = N3.frac (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625) (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (187592765889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187592765888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (462470672833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462470672832 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-87285141055 : Int) * 1 < (0 : Int) * 462470672833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87285141054 rfl
  have hBridge16 : q11EdgeS002G005082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082P04LogY) = N3.frac (87285141055) (462470672833) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-87285141055) (462470672833))
  have hInt18 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-87285141055 : Int) * (44845130600025096809271358160567328090625747783525588946834990192827501374593009280735031880708962027477696459704506276 : Int) * (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) = (-3914313550053087361537280928816544571214732218499884636426441014790490106764557208285881351787603683971029521351781953919792761180 : Int) * 462470672833 * 44307492239978106934947303060826981756050618847231416887701266054474736598980051404422634879354785876219809193714996451 := rfl
  have hBridge22 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0) = N3.frac (-3914313550053087361537280928816544571214732218499884636426441014790490106764557208285881351787603683971029521351781953919792761180) (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3914313550053087361537280928816544571214732218499884636426441014790490106764557208285881351787603683971029521351781953919792761180 : Int) * (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) = (-7828627100106174723074561857633089142429464436999769272852882029580980213529114416571762703575207367942059042703563907839585522360 : Int) * 1 * 20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) = N3.frac (-7828627100106174723074561857633089142429464436999769272852882029580980213529114416571762703575207367942059042703563907839585522360) (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44268475700246055440390423260904865895007769018027340582130375785298010718143050544848306902666525510900006096160367797286430695767055055282913033234113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87285141055 : Int) * (195561705888133693273979343687033666152624198371429753266196782593237777782166988667506058563597768503354322971973339106230712890625 : Int) * (44268475700246055440390423260904865895007769018027340582130375785298010718143050544848306902666525510900006096160367797286430695767055055282913033234113 : Int) = (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * 462470672833 * 95721692856903767706570557973309907753978863894234026062161693305207730437239512326584448007162885176280589624759246657400965374409841276161 := rfl
  have hBridge32 : ((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) = N3.frac (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375) (44268475700246055440390423260904865895007769018027340582130375785298010718143050544848306902666525510900006096160367797286430695767055055282913033234113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (462470672833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-87285141055 : Int) * (-87285141055 : Int) * (213879123230607724245889 : Int) = (7618695848991246513025 : Int) * 462470672833 * 462470672833 := rfl
  have hBridge37 : (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) = N3.frac (7618695848991246513025) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082P04LogY ^ 2) = (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogY) := pow_two q11EdgeS002G005082P04LogY
  have hBridge39 : (q11EdgeS002G005082P04LogY ^ 2) = N3.frac (7618695848991246513025) (213879123230607724245889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 213879123230607724245889 - (7618695848991246513025 : Int) * 1) * (213879123230607724245889 : Int) = (206260427381616477732864 : Int) * 1 * 213879123230607724245889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2)) = N3.frac (206260427381616477732864) (213879123230607724245889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (44268475700246055440390423260904865895007769018027340582130375785298010718143050544848306902666525510900006096160367797286430695767055055282913033234113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (213879123230607724245889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (42691566056311397343780804504557847781916247952439992815631217231233719247771364462679474642515367614466716660063106159160622654766166422146109237362688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (206260427381616477732864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * 213879123230607724245889 * (42691566056311397343780804504557847781916247952439992815631217231233719247771364462679474642515367614466716660063106159160622654766166422146109237362688 : Int) = (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * 44268475700246055440390423260904865895007769018027340582130375785298010718143050544848306902666525510900006096160367797286430695767055055282913033234113 * (206260427381616477732864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))) = N3.frac (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375) (42691566056311397343780804504557847781916247952439992815631217231233719247771364462679474642515367614466716660063106159160622654766166422146109237362688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (42691566056311397343780804504557847781916247952439992815631217231233719247771364462679474642515367614466716660063106159160622654766166422146109237362688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * (21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 : Int) = (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * 1 * 42691566056311397343780804504557847781916247952439992815631217231233719247771364462679474642515367614466716660063106159160622654766166422146109237362688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2)))) = N3.frac (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375) (21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G005082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G005082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((750371063557 : Int) * 274877906944 - (187592765889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G005082P04LogUp - q11EdgeS002G005082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750371063556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187592765889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (750371063556 : Int) = (1 : Int) * 1099511627776 * (187592765889 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082P04LogUp - q11EdgeS002G005082P04LogDown) / q11EdgeS002G005082P04LogDown) = N3.frac (1) (750371063556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7828627100106174723074561857633089142429464436999769272852882029580980213529114416571762703575207367942059042703563907839585522360 : Int) * 21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 - (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * 20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683) * (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) = (-269122662476498566276359987189822380658741540138995331311163124176567676311655679307161211285779827409108731715697839693805972192859550942732848762749215 : Int) * 20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 * 21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) = N3.frac (-269122662476498566276359987189822380658741540138995331311163124176567676311655679307161211285779827409108731715697839693805972192859550942732848762749215) (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-269122662476498566276359987189822380658741540138995331311163124176567676311655679307161211285779827409108731715697839693805972192859550942732848762749215 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352) * (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 : Int) = (337313705839629846619795927143407614671607719834502910607433501395594274219197585558124328183401314552524103148499711613598555946262401531556985665482301465549413473109 : Int) * 704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogK : Rat) * L2.lo)) = N3.frac (337313705839629846619795927143407614671607719834502910607433501395594274219197585558124328183401314552524103148499711613598555946262401531556985665482301465549413473109) (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7828627100106174723074561857633089142429464436999769272852882029580980213529114416571762703575207367942059042703563907839585522360 : Int) * 21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 + (17069631083402173468117391774879057324665582313256547295863833132037928122871190669407852816790721912098518321252719715586695404031409912109375 : Int) * 20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683) * (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) = (-269122661349902914771816538294074523516723756711066898636231002649554689597152423197662627104861541500921085517195630491126470964137654276659794563530465 : Int) * 20490915747765601415394702607939414578121345567085144207311123314918874665330754474548262544549901605094020612420253643536177115683 * 21345783028155698671890402252278923890958123976219996407815608615616859623885682231339737321257683807233358330031553079580311327383083211073054618681344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) = N3.frac (-269122661349902914771816538294074523516723756711066898636231002649554689597152423197662627104861541500921085517195630491126470964137654276659794563530465) (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750371063556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-269122661349902914771816538294074523516723756711066898636231002649554689597152423197662627104861541500921085517195630491126470964137654276659794563530465 : Int) * 750371063556 + (1 : Int) * 704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352) * (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) = (-269122661348964164766464595433777013557974469291734452595376119786431008330650026658134962726288843346228140765900732085414525568862851903276092230696673 : Int) * 704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 * 750371063556 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogUp - q11EdgeS002G005082P04LogDown) / q11EdgeS002G005082P04LogDown)) = N3.frac (-269122661348964164766464595433777013557974469291734452595376119786431008330650026658134962726288843346228140765900732085414525568862851903276092230696673) (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-269122661348964164766464595433777013557974469291734452595376119786431008330650026658134962726288843346228140765900732085414525568862851903276092230696673 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352) * (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 : Int) = (337313706377280146412707558458592991417361884242190711821933089681310897403364247210525757023403107026388188161412516569876807724759516448696543065069849479203560432811 : Int) * 704410839929138056172383274325204488401618091215259881457915084315356367588227513634211331601503565638700824891041251626150273803641745965410802416484352 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogUp - q11EdgeS002G005082P04LogDown) / q11EdgeS002G005082P04LogDown)) + ((q11EdgeS002G005082P04LogK : Rat) * L2.hi)) = N3.frac (337313706377280146412707558458592991417361884242190711821933089681310897403364247210525757023403107026388188161412516569876807724759516448696543065069849479203560432811) (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104174448253 : Int) * 335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 ≤ (337313705839629846619795927143407614671607719834502910607433501395594274219197585558124328183401314552524103148499711613598555946262401531556985665482301465549413473109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41265987695921310214812736709376219203759859393416445252129870598971810370950548839894268455038733427759734546598531319478082326135117267243359576985993980142193475584 rfl
  have hInt115 : (337313705839629846619795927143407614671607719834502910607433501395594274219197585558124328183401314552524103148499711613598555946262401531556985665482301465549413473109 : Int) * 1099511627776 < ((1104174448253 : Int)+1) * 335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294623275423365253740677029566604009411818835529631517631778918232432097208579935185208028184166992069820233377062343822691046951877037295425823399014006019857806524415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogK : Rat) * L2.lo))) = N3.frac (1104174448253) 1099511627776 := root129_rdn_cert (1104174448253 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104174450014 : Int)-1) * 335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 < (337313706377280146412707558458592991417361884242190711821933089681310897403364247210525757023403107026388188161412516569876807724759516448696543065069849479203560432811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28919197310232202435873383900152860412793996601753818882767255213200853901031587918454489149007906819620345534959404864740370488589205150171909330412591534809689358335 rfl
  have hInt119 : (337313706377280146412707558458592991417361884242190711821933089681310897403364247210525757023403107026388188161412516569876807724759516448696543065069849479203560432811 : Int) * 1099511627776 ≤ (1104174450014 : Int) * 335889263119286563955489766275980228615578694923047962883908788831403907579530484025102296639205725497579967923660875142169129278012154562669182976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306970065809054361519616382375827368202784698321294144001141533618203053678498896106647807490197818677959622388701470277428758789422949412497273645587408465190310641664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogUp - q11EdgeS002G005082P04LogDown) / q11EdgeS002G005082P04LogDown)) + ((q11EdgeS002G005082P04LogK : Rat) * L2.hi))) = N3.frac (1104174450014) 1099511627776 := root129_rup_cert (1104174450014 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082P04LogPositive.lo = N3.frac (1104174448253) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082P04LogPositive.hi = N3.frac (552087225007) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104174448253 : Int) * 1099511627776 = (1104174448253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogK : Rat) * L2.lo))) = q11EdgeS002G005082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104174450014 : Int) * 549755813888 = (552087225007 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082P04LogY * q11EdgeS002G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P04LogY) * q11EdgeS002G005082P04LogP6) / ((1 : Rat) - (q11EdgeS002G005082P04LogY ^ 2))))) + ((q11EdgeS002G005082P04LogUp - q11EdgeS002G005082P04LogDown) / q11EdgeS002G005082P04LogDown)) + ((q11EdgeS002G005082P04LogK : Rat) * L2.hi))) = q11EdgeS002G005082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082P04LogValue : QI := ⟨((1104174448253 : Rat) / 1099511627776), ((552087225007 : Rat) / 549755813888)⟩
theorem q11EdgeS002G005082P04LogValue_exact : logI q11EdgeS002G005082P04LogArgument = q11EdgeS002G005082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P04LogArgument q11EdgeS002G005082P04LogK q11EdgeS002G005082P04LogPositive q11EdgeS002G005082P04LogValue q11EdgeS002G005082P04LogK_exact q11EdgeS002G005082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04LogArgument = N3.frac (110137248420860409051709313627634048580921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (110137248420860409051709313627634048580921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110137248420860409051709313627634048580920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P04LogPositive.lo = N3.frac (1104174448253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082P04LogPositive.hi = N3.frac (552087225007) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G005082P04LogValue.lo = N3.frac (1104174448253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082P04LogValue.hi = N3.frac (552087225007) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1104174448253 : Int) * 1099511627776 = (1104174448253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082P04LogPositive.lo = q11EdgeS002G005082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552087225007 : Int) * 549755813888 = (552087225007 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G005082P04LogPositive.hi = q11EdgeS002G005082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P04AtanMagnitude : Rat := ((330503525067724247339 : Rat) / 30077705010000000000)
def q11EdgeS002G005082P04AtanReduced : Rat := ((30077705010000000000 : Rat) / 330503525067724247339)
def q11EdgeS002G005082P04AtanRatio : Rat := ((30077705010000000000 : Rat) / 330503525067724247339)
def q11EdgeS002G005082P04AtanDown : Rat := ((100061826537 : Rat) / 1099511627776)
def q11EdgeS002G005082P04AtanUp : Rat := ((50030913269 : Rat) / 549755813888)
def q11EdgeS002G005082P04AtanIndex : Nat := 0
theorem q11EdgeS002G005082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P04AtanArgument = q11EdgeS002G005082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P04AtanArgument = N3.frac (330503525067724247339) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (330503525067724247339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330503525067724247339 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P04AtanMagnitude = N3.frac (330503525067724247339) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330503525067724247339 : Int) * 30077705010000000000 = (330503525067724247339 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P04AtanArgument = q11EdgeS002G005082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P04AtanMagnitude = q11EdgeS002G005082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P04AtanMagnitude = N3.frac (330503525067724247339) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (330503525067724247339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300425820057724247338 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (330503525067724247339 : Int) = (30077705010000000000 : Int) * 1 * (330503525067724247339 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P04AtanMagnitude) = N3.frac (30077705010000000000) (330503525067724247339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P04AtanReduced = N3.frac (30077705010000000000) (330503525067724247339) := rfl
  have hInt14 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 330503525067724247339 = (30077705010000000000 : Int) * 330503525067724247339 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P04AtanMagnitude) = q11EdgeS002G005082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P04AtanIndex_exact : atIdx q11EdgeS002G005082P04AtanReduced = q11EdgeS002G005082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P04AtanReduced = N3.frac (30077705010000000000) (330503525067724247339) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (330503525067724247339 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330503525067724247338 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30077705010000000000 : Int) * 8 < (1 : Int) * 330503525067724247339 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89881884987724247338 rfl
  have hBridge13 : q11EdgeS002G005082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P04AtanIndex]
theorem q11EdgeS002G005082P04AtanRatio_exact : (q11EdgeS002G005082P04AtanReduced - (q11EdgeS002G005082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P04AtanReduced * ((q11EdgeS002G005082P04AtanIndex : Rat) / 4)) = q11EdgeS002G005082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P04AtanReduced = N3.frac (30077705010000000000) (330503525067724247339) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 1 - (0 : Int) * 330503525067724247339) * (330503525067724247339 : Int) = (30077705010000000000 : Int) * 330503525067724247339 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P04AtanReduced - ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (30077705010000000000) (330503525067724247339) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330503525067724247339 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P04AtanReduced * ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P04AtanReduced * ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30077705010000000000 : Int) * 1 * (330503525067724247339 : Int) = (30077705010000000000 : Int) * 330503525067724247339 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P04AtanReduced - ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P04AtanReduced * ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30077705010000000000) (330503525067724247339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P04AtanRatio = N3.frac (30077705010000000000) (330503525067724247339) := rfl
  have hInt35 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (330503525067724247339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30077705010000000000 : Int) * 330503525067724247339 = (30077705010000000000 : Int) * 330503525067724247339 := rfl
  have hBridge38 : ((q11EdgeS002G005082P04AtanReduced - ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P04AtanReduced * ((q11EdgeS002G005082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P04AtanDown_exact : rdn q11EdgeS002G005082P04AtanRatio = q11EdgeS002G005082P04AtanDown := by
  have hBridge1 : q11EdgeS002G005082P04AtanRatio = N3.frac (30077705010000000000) (330503525067724247339) := rfl
  have hInt2 : 0 < (330503525067724247339 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100061826537 : Int) * 330503525067724247339 ≤ (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117795543176098164957 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 < ((100061826537 : Int)+1) * 330503525067724247339 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212707981891626082381 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P04AtanRatio) = N3.frac (100061826537) 1099511627776 := root129_rdn_cert (100061826537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100061826537 : Int) * 1099511627776 = (100061826537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P04AtanRatio) = q11EdgeS002G005082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P04AtanUp_exact : rup q11EdgeS002G005082P04AtanRatio = q11EdgeS002G005082P04AtanUp := by
  have hBridge1 : q11EdgeS002G005082P04AtanRatio = N3.frac (30077705010000000000) (330503525067724247339) := rfl
  have hInt2 : 0 < (330503525067724247339 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100061826538 : Int)-1) * 330503525067724247339 < (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117795543176098164956 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 ≤ (100061826538 : Int) * 330503525067724247339 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212707981891626082382 rfl
  have hBridge5 : (rup q11EdgeS002G005082P04AtanRatio) = N3.frac (100061826538) 1099511627776 := root129_rup_cert (100061826538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P04AtanUp = N3.frac (50030913269) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100061826538 : Int) * 549755813888 = (50030913269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P04AtanRatio) = q11EdgeS002G005082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P04AtanH0 : Rat := ((991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G005082P04AtanH1 : Rat := ((818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G005082P04AtanH2 : Rat := ((135247553012016275537475585618688048287294024384885562995930047790319956557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G005082P04AtanH3 : Rat := ((15973661488959770328694456456208080892091381984231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G005082P04AtanH4 : Rat := ((13208072693591634825056615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G005082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P04AtanP1 : Rat := ((10012369129920677412369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G005082P04AtanP2 : Rat := ((100247535593788542844589603610848477674192161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G005082P04AtanP3 : Rat := ((1003715330729872732197921251403122074125922708091815875241944239409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G005082P04AtanP4 : Rat := ((10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G005082P04AtanP5 : Rat := ((100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G005082P04AtanP6 : Rat := ((1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G005082P04AtanH6_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 6 0 = q11EdgeS002G005082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P04AtanH5_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 5 1 = q11EdgeS002G005082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10012369129920677412369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH6)) = q11EdgeS002G005082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P04AtanDown ^ 2) 5 0 q11EdgeS002G005082P04AtanH6 q11EdgeS002G005082P04AtanH5 q11EdgeS002G005082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_438cd1f37a1f5202 : q11EdgeS002G005082P04AtanH4 = N3.frac (13208072693591634825056615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanH4_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 4 2 = q11EdgeS002G005082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH4 = N3.frac (13208072693591634825056615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_438cd1f37a1f5202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10012369129920677412369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10012369129920677412369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH5) = N3.frac (-10012369129920677412369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10012369129920677412369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13208072693591634825056615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH5)) = N3.frac (13208072693591634825056615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13208072693591634825056615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13208072693591634825056615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH5)) = q11EdgeS002G005082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P04AtanDown ^ 2) 4 1 q11EdgeS002G005082P04AtanH5 q11EdgeS002G005082P04AtanH4 q11EdgeS002G005082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50087c9d809f71ab : q11EdgeS002G005082P04AtanH3 = N3.frac (15973661488959770328694456456208080892091381984231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanH3_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 3 3 = q11EdgeS002G005082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH3 = N3.frac (15973661488959770328694456456208080892091381984231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50087c9d809f71ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P04AtanH4 = N3.frac (13208072693591634825056615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_438cd1f37a1f5202
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10012369129920677412369 : Int) * (13208072693591634825056615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14693788811451681649439529095861760589125141215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH4) = N3.frac (-14693788811451681649439529095861760589125141215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14693788811451681649439529095861760589125141215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15973661488959770328694456456208080892091381984231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH4)) = N3.frac (15973661488959770328694456456208080892091381984231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15973661488959770328694456456208080892091381984231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15973661488959770328694456456208080892091381984231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH4)) = q11EdgeS002G005082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P04AtanDown ^ 2) 3 2 q11EdgeS002G005082P04AtanH4 q11EdgeS002G005082P04AtanH3 q11EdgeS002G005082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d3f6d03adac7f7c : q11EdgeS002G005082P04AtanH2 = N3.frac (135247553012016275537475585618688048287294024384885562995930047790319956557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanH2_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 2 4 = q11EdgeS002G005082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH2 = N3.frac (135247553012016275537475585618688048287294024384885562995930047790319956557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d3f6d03adac7f7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P04AtanH3 = N3.frac (15973661488959770328694456456208080892091381984231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50087c9d809f71ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10012369129920677412369 : Int) * (15973661488959770328694456456208080892091381984231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-159934195183863568087664387703335486284447134907419355886725941842353239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH3) = N3.frac (-159934195183863568087664387703335486284447134907419355886725941842353239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-159934195183863568087664387703335486284447134907419355886725941842353239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135247553012016275537475585618688048287294024384885562995930047790319956557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH3)) = N3.frac (135247553012016275537475585618688048287294024384885562995930047790319956557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135247553012016275537475585618688048287294024384885562995930047790319956557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135247553012016275537475585618688048287294024384885562995930047790319956557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH3)) = q11EdgeS002G005082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P04AtanDown ^ 2) 2 3 q11EdgeS002G005082P04AtanH3 q11EdgeS002G005082P04AtanH2 q11EdgeS002G005082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3b4afc120cbd0e2 : q11EdgeS002G005082P04AtanH1 = N3.frac (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanH1_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 1 5 = q11EdgeS002G005082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH1 = N3.frac (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3b4afc120cbd0e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P04AtanH2 = N3.frac (135247553012016275537475585618688048287294024384885562995930047790319956557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d3f6d03adac7f7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10012369129920677412369 : Int) * (135247553012016275537475585618688048287294024384885562995930047790319956557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1354148424674822090373320732564904517006890634923174209809987590192572813742054212742479254453533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH2) = N3.frac (-1354148424674822090373320732564904517006890634923174209809987590192572813742054212742479254453533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1354148424674822090373320732564904517006890634923174209809987590192572813742054212742479254453533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH2)) = N3.frac (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH2)) = q11EdgeS002G005082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P04AtanDown ^ 2) 1 4 q11EdgeS002G005082P04AtanH2 q11EdgeS002G005082P04AtanH1 q11EdgeS002G005082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c1931af3a265492 : q11EdgeS002G005082P04AtanH0 = N3.frac (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanH0_exact : hsum (-q11EdgeS002G005082P04AtanDown ^ 2) 0 6 = q11EdgeS002G005082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge8 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (-10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P04AtanH0 = N3.frac (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c1931af3a265492
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P04AtanH1 = N3.frac (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3b4afc120cbd0e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10012369129920677412369 : Int) * (818292563555525915450963394677582850571020569202541793800181056240976875984320449120612965707221161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2731015734195667211065262360089062098439001138340958538763362024897098639937302467034883342105791557206138027189026646803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH1) = N3.frac (-2731015734195667211065262360089062098439001138340958538763362024897098639937302467034883342105791557206138027189026646803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2731015734195667211065262360089062098439001138340958538763362024897098639937302467034883342105791557206138027189026646803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH1)) = N3.frac (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P04AtanDown ^ 2)) * q11EdgeS002G005082P04AtanH1)) = q11EdgeS002G005082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P04AtanDown ^ 2) 0 5 q11EdgeS002G005082P04AtanH1 q11EdgeS002G005082P04AtanH0 q11EdgeS002G005082P04AtanH1_exact hBridge33
theorem q11EdgeS002G005082P04AtanP0_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a32d0649a414d0ab : q11EdgeS002G005082P04AtanP1 = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanP1_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP1 = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32d0649a414d0ab
  have hBridge2 : q11EdgeS002G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge10 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10012369129920677412369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04AtanP0 * (q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10012369129920677412369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10012369129920677412369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P04AtanP0 * (q11EdgeS002G005082P04AtanDown ^ 2)) = q11EdgeS002G005082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04AtanDown ^ 2) 0 q11EdgeS002G005082P04AtanP0 q11EdgeS002G005082P04AtanP1 q11EdgeS002G005082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6cdcee2ec1582fc : q11EdgeS002G005082P04AtanP2 = N3.frac (100247535593788542844589603610848477674192161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanP2_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP2 = N3.frac (100247535593788542844589603610848477674192161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6cdcee2ec1582fc
  have hBridge2 : q11EdgeS002G005082P04AtanP1 = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32d0649a414d0ab
  have hBridge3 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge10 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10012369129920677412369 : Int) * (10012369129920677412369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (100247535593788542844589603610848477674192161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04AtanP1 * (q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (100247535593788542844589603610848477674192161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100247535593788542844589603610848477674192161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (100247535593788542844589603610848477674192161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P04AtanP1 * (q11EdgeS002G005082P04AtanDown ^ 2)) = q11EdgeS002G005082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04AtanDown ^ 2) 1 q11EdgeS002G005082P04AtanP1 q11EdgeS002G005082P04AtanP2 q11EdgeS002G005082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a1cfd600650ac47 : q11EdgeS002G005082P04AtanP3 = N3.frac (1003715330729872732197921251403122074125922708091815875241944239409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanP3_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP3 = N3.frac (1003715330729872732197921251403122074125922708091815875241944239409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a1cfd600650ac47
  have hBridge2 : q11EdgeS002G005082P04AtanP2 = N3.frac (100247535593788542844589603610848477674192161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a6cdcee2ec1582fc
  have hBridge3 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge10 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100247535593788542844589603610848477674192161 : Int) * (10012369129920677412369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1003715330729872732197921251403122074125922708091815875241944239409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04AtanP2 * (q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (1003715330729872732197921251403122074125922708091815875241944239409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1003715330729872732197921251403122074125922708091815875241944239409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1003715330729872732197921251403122074125922708091815875241944239409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P04AtanP2 * (q11EdgeS002G005082P04AtanDown ^ 2)) = q11EdgeS002G005082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04AtanDown ^ 2) 2 q11EdgeS002G005082P04AtanP2 q11EdgeS002G005082P04AtanP3 q11EdgeS002G005082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_933bb63e8645406e : q11EdgeS002G005082P04AtanP4 = N3.frac (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanP4_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP4 = N3.frac (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_933bb63e8645406e
  have hBridge2 : q11EdgeS002G005082P04AtanP3 = N3.frac (1003715330729872732197921251403122074125922708091815875241944239409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a1cfd600650ac47
  have hBridge3 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge10 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1003715330729872732197921251403122074125922708091815875241944239409 : Int) * (10012369129920677412369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04AtanP3 * (q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P04AtanP3 * (q11EdgeS002G005082P04AtanDown ^ 2)) = q11EdgeS002G005082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04AtanDown ^ 2) 3 q11EdgeS002G005082P04AtanP3 q11EdgeS002G005082P04AtanP4 q11EdgeS002G005082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a08461f1c1dd9cef : q11EdgeS002G005082P04AtanP5 = N3.frac (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanP5_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP5 = N3.frac (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a08461f1c1dd9cef
  have hBridge2 : q11EdgeS002G005082P04AtanP4 = N3.frac (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_933bb63e8645406e
  have hBridge3 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge10 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10049568392627900815408825310730341636899498922832654493175027886282204958912663953849921 : Int) * (10012369129920677412369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04AtanP4 * (q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P04AtanP4 * (q11EdgeS002G005082P04AtanDown ^ 2)) = q11EdgeS002G005082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04AtanDown ^ 2) 4 q11EdgeS002G005082P04AtanP4 q11EdgeS002G005082P04AtanP5 q11EdgeS002G005082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51ec1f95d7403c89 : q11EdgeS002G005082P04AtanP6 = N3.frac (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanP6_exact : (q11EdgeS002G005082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P04AtanP6 = N3.frac (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_51ec1f95d7403c89
  have hBridge2 : q11EdgeS002G005082P04AtanP5 = N3.frac (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a08461f1c1dd9cef
  have hBridge3 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100061826537 : Int) * (100061826537 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10012369129920677412369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P04AtanDown ^ 2) = (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanDown) := pow_two q11EdgeS002G005082P04AtanDown
  have hBridge10 : (q11EdgeS002G005082P04AtanDown ^ 2) = N3.frac (10012369129920677412369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100619988343374155931423196393913287458845033598334393516975061552717877358019586031941441132383814701655072849 : Int) * (10012369129920677412369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P04AtanP5 * (q11EdgeS002G005082P04AtanDown ^ 2)) = N3.frac (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P04AtanP5 * (q11EdgeS002G005082P04AtanDown ^ 2)) = q11EdgeS002G005082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P04AtanDown ^ 2) 5 q11EdgeS002G005082P04AtanP5 q11EdgeS002G005082P04AtanP6 q11EdgeS002G005082P04AtanP5_exact hBridge19
def q11EdgeS002G005082P04AtanSeries : QI := ⟨((1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Rat) / (5005 * 2 ^ 520)), ((1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G005082P04AtanShifted : QI := ⟨((1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Rat) / (5005 * 2 ^ 520)), ((1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G005082P04AtanPositive : QI := ⟨((484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G005082P04AtanValue : QI := ⟨((813660936811 : Rat) / 549755813888), ((203415234203 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e25de258b770cb40 : q11EdgeS002G005082P04AtanSeries.lo = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b1e303c48cbe70b : q11EdgeS002G005082P04AtanSeries.hi = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanSeries_exact : atser q11EdgeS002G005082P04AtanRatio = q11EdgeS002G005082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P04AtanRatio q11EdgeS002G005082P04AtanDown q11EdgeS002G005082P04AtanUp q11EdgeS002G005082P04AtanH0 q11EdgeS002G005082P04AtanP6 q11EdgeS002G005082P04AtanSeries
    q11EdgeS002G005082P04AtanDown_exact q11EdgeS002G005082P04AtanUp_exact q11EdgeS002G005082P04AtanH0_exact q11EdgeS002G005082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04AtanDown = N3.frac (100061826537) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082P04AtanUp = N3.frac (50030913269) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082P04AtanH0 = N3.frac (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c1931af3a265492
  have hBridge7 : q11EdgeS002G005082P04AtanP6 = N3.frac (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_51ec1f95d7403c89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100061826537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100061826537 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (100061826537 : Int) * (991435187329264139806463618861070509518497729100910093901040490243252235836546557465378577670747273545616583182318758302957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (99204815737218928661168879381877718825566127162123682784758295178533746157013936718225213621926095184687175503099811038751711828169909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanH0) = N3.frac (99204815737218928661168879381877718825566127162123682784758295178533746157013936718225213621926095184687175503099811038751711828169909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100061826537 : Int) * (1007444465142177801044790513538253744327253849914306572582980218084890850252504178368637859787958931101207468287630650733199508669281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) = N3.frac (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) / (13 : Rat)) = N3.frac (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((99204815737218928661168879381877718825566127162123682784758295178533746157013936718225213621926095184687175503099811038751711828169909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanH0) - ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) / (13 : Rat))) = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((99204815737218928661168879381877718825566127162123682784758295178533746157013936718225213621926095184687175503099811038751711828169909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (100806733316717338170555925733167896278764422491690776580437166620512778598544515745790349167073674165128956083045826596389841103479223122509897 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1559106421272902340379193734024760307766890956018542975433015268712528291507947272198086251946167220421004126267145562105141962019983203003334151880735601864137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanH0) + ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) / (13 : Rat))) = N3.frac (1559106421272902340379193734024760307766890956018542975433015268712528291507947272198086251946167220421004126267145562105141962019983203003334151880735601864137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50030913269 : Int) * 1099511627776 - (100061826537 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G005082P04AtanUp - q11EdgeS002G005082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1559106421272902340379193734024760307766890956018542975433015268712528291507947272198086251946167220421004126267145562105141962019983203003334151880735601864137 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanH0) + ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P04AtanUp - q11EdgeS002G005082P04AtanDown)) = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P04AtanSeries.lo = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e25de258b770cb40
  have hBridge52 : q11EdgeS002G005082P04AtanSeries.hi = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b1e303c48cbe70b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanH0) - ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) / (13 : Rat))) = q11EdgeS002G005082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanH0) + ((q11EdgeS002G005082P04AtanDown * q11EdgeS002G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P04AtanUp - q11EdgeS002G005082P04AtanDown)) = q11EdgeS002G005082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85385ccc0a7f7f44 : q11EdgeS002G005082P04AtanShifted.lo = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fce779a182fc81b7 : q11EdgeS002G005082P04AtanShifted.hi = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanShifted_exact : atanS q11EdgeS002G005082P04AtanReduced = q11EdgeS002G005082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P04AtanReduced q11EdgeS002G005082P04AtanRatio q11EdgeS002G005082P04AtanIndex q11EdgeS002G005082P04AtanSeries q11EdgeS002G005082P04AtanShifted
    q11EdgeS002G005082P04AtanIndex_exact q11EdgeS002G005082P04AtanRatio_exact q11EdgeS002G005082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04AtanSeries.lo = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e25de258b770cb40
  have hBridge5 : q11EdgeS002G005082P04AtanSeries.hi = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b1e303c48cbe70b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P04AtanSeries.lo) = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P04AtanSeries.hi) = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P04AtanShifted.lo = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85385ccc0a7f7f44
  have hBridge17 : q11EdgeS002G005082P04AtanShifted.hi = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce779a182fc81b7
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P04AtanSeries.lo) = q11EdgeS002G005082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P04AtanSeries.hi) = q11EdgeS002G005082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_10360946da78b242 : q11EdgeS002G005082P04AtanPositive.lo = N3.frac (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6859eaebb1a7d82 : q11EdgeS002G005082P04AtanPositive.hi = N3.frac (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P04AtanPositive_exact : atanP q11EdgeS002G005082P04AtanMagnitude = q11EdgeS002G005082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P04AtanMagnitude q11EdgeS002G005082P04AtanReduced q11EdgeS002G005082P04AtanShifted q11EdgeS002G005082P04AtanPositive
    q11EdgeS002G005082P04AtanReduced_exact q11EdgeS002G005082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04AtanMagnitude = N3.frac (330503525067724247339) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (330503525067724247339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300425820057724247338 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P04AtanShifted.lo = N3.frac (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85385ccc0a7f7f44
  have hBridge24 : q11EdgeS002G005082P04AtanShifted.hi = N3.frac (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce779a182fc81b7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1559106421288526691873525275142825201902005753378814709137053449322578372090872257750879178874869352466836903582800495895404602167574920121608989748693584195017 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P04AtanShifted.hi) = N3.frac (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1559106421272824719194539861674368979704076416738408326827696666814561354889649477358565372669042961852145479538038412808958016733503982825684472878931269243447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P04AtanShifted.lo) = N3.frac (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P04AtanPositive.lo = N3.frac (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10360946da78b242
  have hBridge46 : q11EdgeS002G005082P04AtanPositive.hi = N3.frac (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6859eaebb1a7d82
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P04AtanShifted.hi) = q11EdgeS002G005082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P04AtanShifted.lo) = q11EdgeS002G005082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P04AtanValue_exact : atanI q11EdgeS002G005082P04AtanArgument = q11EdgeS002G005082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P04AtanArgument q11EdgeS002G005082P04AtanMagnitude q11EdgeS002G005082P04AtanPositive q11EdgeS002G005082P04AtanValue
    q11EdgeS002G005082P04AtanMagnitude_exact q11EdgeS002G005082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04AtanArgument = N3.frac (330503525067724247339) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (330503525067724247339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330503525067724247339 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P04AtanPositive.lo = N3.frac (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10360946da78b242
  have hBridge10 : q11EdgeS002G005082P04AtanPositive.hi = N3.frac (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6859eaebb1a7d82
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1627321873622 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154977247535241022313757631219267617314035376452437543681947393120934570591587520902060240669595324978650036821023105244814994521339496814120322018621945848901416527748661248 rfl
  have hInt13 : (484959582288583543696025483964369993647711685270956899518763036443556587858933187868540664868417838674171032932557092455089068261868934918809491348953753956576104549684624923 : Int) * 1099511627776 < ((1627321873622 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172689152315162778874562657433175057822850492356473241745330072825488422428520402041755095572227681152153720260145657863207652858903631030517863593074591751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P04AtanPositive.lo) = N3.frac (1627321873622) 1099511627776 := root129_rdn_cert (1627321873622 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1627321873624 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156605083562998482722532207192483602595631898663275435925286383643841672298276198380720915007329702747053099631758970116781456468655882722659837255553704127319828135344603135 rfl
  have hInt17 : (484959582288883035058881036526908912643695579054314754646868974243030543511861940852117876540019888729996742305049663965510821297039620525424825015652377031246416144247013861 : Int) * 1099511627776 ≤ (1627321873624 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171061316287405318465788081459959072541253970145635349501991082302581320721831724563094421234493303383750657449409792991241190911587245121978348356142833472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G005082P04AtanPositive.hi) = N3.frac (1627321873624) 1099511627776 := root129_rup_cert (1627321873624 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P04AtanValue.lo = N3.frac (813660936811) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G005082P04AtanValue.hi = N3.frac (203415234203) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627321873622 : Int) * 549755813888 = (813660936811 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P04AtanPositive.lo) = q11EdgeS002G005082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627321873624 : Int) * 137438953472 = (203415234203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P04AtanPositive.hi) = q11EdgeS002G005082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P04 : EV := ⟨⟨((-328532079339 : Rat) / 549755813888), ((-164266039307 : Rat) / 274877906944)⟩, ⟨((1104174448253 : Rat) / 2199023255552), ((552087225007 : Rat) / 1099511627776)⟩, ⟨((813660936811 : Rat) / 549755813888), ((203415234203 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G005082P04AtU_exact : edge q11EdgeS002G005082P04U q11EdgeS002G005082Y = q11EdgeS002G005082P04 := by
  refine q11Edge082_exact q11EdgeS002G005082P04U q11EdgeS002G005082Y q11EdgeS002G005082P04LogArgument q11EdgeS002G005082P04AtanArgument q11EdgeS002G005082P04LogValue q11EdgeS002G005082P04AtanValue q11EdgeS002G005082P04
    q11EdgeS002G005082P04LogArgument_exact q11EdgeS002G005082P04AtanArgument_exact q11EdgeS002G005082P04LogValue_exact q11EdgeS002G005082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P04U = N3.frac (330503525067724247339) (200862558245140805000) := rfl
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
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (330503525067724247339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330503525067724247339 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P04LogValue.lo = N3.frac (1104174448253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082P04LogValue.hi = N3.frac (552087225007) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1104174448253 : Int) * (2199023255552 : Int) = (1104174448253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) = N3.frac (1104174448253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (552087225007 : Int) * (1099511627776 : Int) = (552087225007 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) = N3.frac (552087225007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P04AtanValue.lo = N3.frac (813660936811) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G005082P04AtanValue.hi = N3.frac (203415234203) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1104174448253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094848807299 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1094848807299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (33977033596210211776595230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (330503525067724247339 : Int) * (-1094848807299 : Int) * (33977033596210211776595230720000 : Int) = (-27834722325270233876871278809797 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) - (1 : Rat))) = N3.frac (-27834722325270233876871278809797) (33977033596210211776595230720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (813660936811 : Int) * (172539623730754981678022656 : Int) = (38239146305564856442359375 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.lo) = N3.frac (38239146305564856442359375) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (33977033596210211776595230720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27834722325270233876871278809797 : Int) * 172539623730754981678022656 + (38239146305564856442359375 : Int) * 33977033596210211776595230720000) * (441701436750732753095737999360000 : Int) = (-263959175686267007906886624527361 : Int) * 33977033596210211776595230720000 * 172539623730754981678022656 := rfl
  have hBridge57 : ((q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.lo)) = N3.frac (-263959175686267007906886624527361) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((552087225007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547424402769 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) - (1 : Rat)) = N3.frac (-547424402769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (330503525067724247339 : Int) * (-547424402769 : Int) * (220850718375366376547868999680000 : Int) = (-180925694823248166377532112481691 : Int) * 200862558245140805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) - (1 : Rat))) = N3.frac (-180925694823248166377532112481691) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43134905932688745419505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (203415234203 : Int) * (43134905932688745419505664 : Int) = (9559786576402963214109375 : Int) * 40172511649028161 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.hi) = N3.frac (9559786576402963214109375) (43134905932688745419505664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43134905932688745419505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-180925694823248166377532112481691 : Int) * 43134905932688745419505664 + (9559786576402963214109375 : Int) * 220850718375366376547868999680000) * (220850718375366376547868999680000 : Int) = (-131979587552064994721292112481691 : Int) * 220850718375366376547868999680000 * 43134905932688745419505664 := rfl
  have hBridge77 : ((q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.hi)) = N3.frac (-131979587552064994721292112481691) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-657064158678 : Int) * 441701436750732753095737999360000 ≤ (-263959175686267007906886624527361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265446660203813362632482686500864 rfl
  have hInt80 : (-263959175686267007906886624527361 : Int) * 1099511627776 < ((-657064158678 : Int)+1) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176254776546919390463255312859135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.lo))) = N3.frac (-657064158678) 1099511627776 := root129_rdn_cert (-657064158678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220850718375366376547868999680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-657064157228 : Int)-1) * 220850718375366376547868999680000 < (-131979587552064994721292112481691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153242784372276609900712279670783 rfl
  have hInt84 : (-131979587552064994721292112481691 : Int) * 1099511627776 ≤ (-657064157228 : Int) * 220850718375366376547868999680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67607934003089766647156720009216 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.hi))) = N3.frac (-657064157228) 1099511627776 := root129_rup_cert (-657064157228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P04.g.lo = N3.frac (-328532079339) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-657064158678 : Int) * 549755813888 = (-328532079339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.lo))) = q11EdgeS002G005082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P04.g.hi = N3.frac (-164266039307) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-657064157228 : Int) * 274877906944 = (-164266039307 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P04AtanValue.hi))) = q11EdgeS002G005082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P04.l.lo = N3.frac (1104174448253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1104174448253 : Int) * 2199023255552 = (1104174448253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.lo) = q11EdgeS002G005082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P04.l.hi = N3.frac (552087225007) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (552087225007 : Int) * 1099511627776 = (552087225007 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P04LogValue.hi) = q11EdgeS002G005082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P04.a.lo = N3.frac (813660936811) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (813660936811 : Int) * 549755813888 = (813660936811 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G005082P04AtanValue.lo = q11EdgeS002G005082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P04.a.hi = N3.frac (203415234203) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203415234203 : Int) * 137438953472 = (203415234203 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G005082P04AtanValue.hi = q11EdgeS002G005082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P04_exact : edge (q11EdgeS002G005082X - pinnedEdge 4) q11EdgeS002G005082Y = q11EdgeS002G005082P04 := by
  rw [q11EdgeS002G005082P04U_exact]
  exact q11EdgeS002G005082P04AtU_exact

end Li2Lean.P0.Q11Data
end
