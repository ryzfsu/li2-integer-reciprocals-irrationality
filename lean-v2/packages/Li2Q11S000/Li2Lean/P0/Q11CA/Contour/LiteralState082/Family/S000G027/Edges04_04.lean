/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082P04U : Rat := ((517499811891581342219 : Rat) / 312639066994466405000)
def q11EdgeS000G027082P04LogArgument : Rat := ((268033955690847472242741181011033591843961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082P04AtanArgument : Rat := ((517499811891581342219 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082P04U_exact : q11EdgeS000G027082X - pinnedEdge 4 = q11EdgeS000G027082P04U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (24 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (517499811891581342219 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 4) = N3.frac (517499811891581342219) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P04U = N3.frac (517499811891581342219) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517499811891581342219 : Int) * 312639066994466405000 = (517499811891581342219 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 4) = q11EdgeS000G027082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P04LogArgument_exact : q11EdgeS000G027082P04U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P04LogArgument := by
  have hBridge1 : q11EdgeS000G027082P04U = N3.frac (517499811891581342219) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517499811891581342219 : Int) * (517499811891581342219 : Int) * (97743186211170453044118890673624025000000 : Int) = (267806055307822073973834931011033591843961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082P04U * q11EdgeS000G027082P04U) = N3.frac (267806055307822073973834931011033591843961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04U ^ 2) = (q11EdgeS000G027082P04U * q11EdgeS000G027082P04U) := pow_two q11EdgeS000G027082P04U
  have hBridge8 : (q11EdgeS000G027082P04U ^ 2) = N3.frac (267806055307822073973834931011033591843961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((267806055307822073973834931011033591843961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (268033955690847472242741181011033591843961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P04U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (268033955690847472242741181011033591843961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P04LogArgument = N3.frac (268033955690847472242741181011033591843961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268033955690847472242741181011033591843961 : Int) * 97743186211170453044118890673624025000000 = (268033955690847472242741181011033591843961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P04U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P04AtanArgument_exact : q11EdgeS000G027082P04U / q11EdgeS000G027082Y = q11EdgeS000G027082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P04U = N3.frac (517499811891581342219) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517499811891581342219 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (517499811891581342219 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P04U / q11EdgeS000G027082Y) = N3.frac (517499811891581342219) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P04AtanArgument = N3.frac (517499811891581342219) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517499811891581342219 : Int) * 15096369862500000000 = (517499811891581342219 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P04U / q11EdgeS000G027082Y) = q11EdgeS000G027082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P04LogK : Int := 2
def q11EdgeS000G027082P04LogDown : Rat := ((23555546295 : Rat) / 34359738368)
def q11EdgeS000G027082P04LogUp : Rat := ((753777481441 : Rat) / 1099511627776)
def q11EdgeS000G027082P04LogY : Rat := ((-10804192073 : Rat) / 57915284663)
theorem q11EdgeS000G027082P04LogK_exact : logRed q11EdgeS000G027082P04LogArgument = q11EdgeS000G027082P04LogK := by
  have hBridge1 : q11EdgeS000G027082P04LogArgument = N3.frac (268033955690847472242741181011033591843961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5958117609005534589762734055727317461641 : Int) * 268033955690847472242741181011033591843961 + (-16338508013876664539403741608947403352123 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P04LogArgument.num = (268033955690847472242741181011033591843961 : Int) ∧ q11EdgeS000G027082P04LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (5958117609005534589762734055727317461641) (-16338508013876664539403741608947403352123) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268033955690847472242741181011033591843961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268033955690847472242741181011033591843961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268033955690847472242741181011033591843961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195486372422340906088237781347248050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268033955690847472242741181011033591843961 : Int) * 1 * (195486372422340906088237781347248050000000 : Int) = (268033955690847472242741181011033591843961 : Int) * 97743186211170453044118890673624025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P04LogArgument / pow2z (1 : Int)) = N3.frac (268033955690847472242741181011033591843961) (195486372422340906088237781347248050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195486372422340906088237781347248050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195486372422340906088237781347248049999999 rfl
  have hInt41 : (4 : Int) * 195486372422340906088237781347248050000000 < (268033955690847472242741181011033591843961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22156377383178792375272417644108575531882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268033955690847472242741181011033591843961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G027082P04LogDown_exact : rdn (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK) = q11EdgeS000G027082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogArgument = N3.frac (268033955690847472242741181011033591843961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268033955690847472242741181011033591843961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (268033955690847472242741181011033591843961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK) = N3.frac (268033955690847472242741181011033591843961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390972744844681812176475562694496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753777481440 : Int) * 390972744844681812176475562694496100000000 ≤ (268033955690847472242741181011033591843961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175962469992458870146115576667172505460736 rfl
  have hInt18 : (268033955690847472242741181011033591843961 : Int) * 1099511627776 < ((753777481440 : Int)+1) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215010274852222942030359986027323594539263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK)) = N3.frac (753777481440) 1099511627776 := root129_rdn_cert (753777481440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P04LogDown = N3.frac (23555546295) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753777481440 : Int) * 34359738368 = (23555546295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK)) = q11EdgeS000G027082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P04LogUp_exact : rup (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK) = q11EdgeS000G027082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogArgument = N3.frac (268033955690847472242741181011033591843961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268033955690847472242741181011033591843961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (268033955690847472242741181011033591843961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK) = N3.frac (268033955690847472242741181011033591843961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390972744844681812176475562694496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753777481441 : Int)-1) * 390972744844681812176475562694496100000000 < (268033955690847472242741181011033591843961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175962469992458870146115576667172505460735 rfl
  have hInt18 : (268033955690847472242741181011033591843961 : Int) * 1099511627776 ≤ (753777481441 : Int) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215010274852222942030359986027323594539264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK)) = N3.frac (753777481441) 1099511627776 := root129_rup_cert (753777481441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P04LogUp = N3.frac (753777481441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753777481441 : Int) * 1099511627776 = (753777481441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P04LogArgument / pow2z q11EdgeS000G027082P04LogK)) = q11EdgeS000G027082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P04LogY_exact : logCoordinate q11EdgeS000G027082P04LogDown = q11EdgeS000G027082P04LogY := by
  have hBridge1 : q11EdgeS000G027082P04LogDown = N3.frac (23555546295) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((23555546295 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10804192073 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P04LogDown - (1 : Rat)) = N3.frac (-10804192073) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((23555546295 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57915284663 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P04LogDown + (1 : Rat)) = N3.frac (57915284663) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10804192073 : Int) * 34359738368 * (57915284663 : Int) = (-10804192073 : Int) * 34359738368 * (57915284663 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P04LogDown - (1 : Rat)) / (q11EdgeS000G027082P04LogDown + (1 : Rat))) = N3.frac (-10804192073) (57915284663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P04LogDown = ((q11EdgeS000G027082P04LogDown - (1 : Rat)) / (q11EdgeS000G027082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P04LogDown = N3.frac (-10804192073) (57915284663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt23 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10804192073 : Int) * 57915284663 = (-10804192073 : Int) * 57915284663 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P04LogDown = q11EdgeS000G027082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P04LogH0 : Rat := ((1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852 : Rat) / 1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785)
def q11EdgeS000G027082P04LogH1 : Rat := ((149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523 : Rat) / 438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265)
def q11EdgeS000G027082P04LogH2 : Rat := ((26819418021495266619506135423526333860368516713572786247644992266592 : Rat) / 130756236152299881335615090882384026639661108880587176380092301016185)
def q11EdgeS000G027082P04LogH3 : Rat := ((1144808616845557355284888646923253463604049999 : Rat) / 7796613684977484833948473027314760571741948373)
def q11EdgeS000G027082P04LogH4 : Rat := ((37946557270712037595220 : Rat) / 332063839562035979333331)
def q11EdgeS000G027082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P04LogP1 : Rat := ((116730566350276037329 : Rat) / 3354180197596323023569)
def q11EdgeS000G027082P04LogP2 : Rat := ((13626025120456196309995898754907001454241 : Rat) / 11250524797947308562696209274624474129497761)
def q11EdgeS000G027082P04LogP3 : Rat := ((1590573629413940057211739059528465045227084493715177801362289 : Rat) / 37736287489841235594694109922765952854159050181987641090935729009)
def q11EdgeS000G027082P04LogP4 : Rat := ((185668560583303299159518962135932924312973146801230068946070251469423288816886081 : Rat) / 126574308229227328159945656757085615972074953282273621947308168279283014375098104013121)
def q11EdgeS000G027082P04LogP5 : Rat := ((21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649 : Rat) / 424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849)
def q11EdgeS000G027082P04LogP6 : Rat := ((2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521 : Rat) / 1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081)
theorem q11EdgeS000G027082P04LogH6_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 6 0 = q11EdgeS000G027082P04LogH6 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P04LogH5_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 5 1 = q11EdgeS000G027082P04LogH5 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116730566350276037329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3354180197596323023569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH6)) = q11EdgeS000G027082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 5 0 q11EdgeS000G027082P04LogH6 q11EdgeS000G027082P04LogH5 q11EdgeS000G027082P04LogH6_exact hBridge32
theorem q11EdgeS000G027082P04LogH4_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 4 2 = q11EdgeS000G027082P04LogH4 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH4 = N3.frac (37946557270712037595220) (332063839562035979333331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36895982173559553259259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116730566350276037329 : Int) * (1 : Int) * (36895982173559553259259 : Int) = (116730566350276037329 : Int) * 3354180197596323023569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH5) = N3.frac (116730566350276037329) (36895982173559553259259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36895982173559553259259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332063839562035979333331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36895982173559553259259 + (116730566350276037329 : Int) * 9) * (332063839562035979333331 : Int) = (37946557270712037595220 : Int) * 9 * 36895982173559553259259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH5)) = N3.frac (37946557270712037595220) (332063839562035979333331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332063839562035979333331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332063839562035979333331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37946557270712037595220 : Int) * 332063839562035979333331 = (37946557270712037595220 : Int) * 332063839562035979333331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH5)) = q11EdgeS000G027082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 4 1 q11EdgeS000G027082P04LogH5 q11EdgeS000G027082P04LogH4 q11EdgeS000G027082P04LogH5_exact hBridge32
theorem q11EdgeS000G027082P04LogH3_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 3 3 = q11EdgeS000G027082P04LogH3 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH3 = N3.frac (1144808616845557355284888646923253463604049999) (7796613684977484833948473027314760571741948373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P04LogH4 = N3.frac (37946557270712037595220) (332063839562035979333331) := rfl
  have hInt19 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332063839562035979333331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1113801954996783547706924718187822938820278339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116730566350276037329 : Int) * (37946557270712037595220 : Int) * (1113801954996783547706924718187822938820278339 : Int) = (4429523121253401082566275533632932111967380 : Int) * 3354180197596323023569 * 332063839562035979333331 := rfl
  have hBridge23 : ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH4) = N3.frac (4429523121253401082566275533632932111967380) (1113801954996783547706924718187822938820278339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1113801954996783547706924718187822938820278339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7796613684977484833948473027314760571741948373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1113801954996783547706924718187822938820278339 + (4429523121253401082566275533632932111967380 : Int) * 7) * (7796613684977484833948473027314760571741948373 : Int) = (1144808616845557355284888646923253463604049999 : Int) * 7 * 1113801954996783547706924718187822938820278339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH4)) = N3.frac (1144808616845557355284888646923253463604049999) (7796613684977484833948473027314760571741948373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7796613684977484833948473027314760571741948373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7796613684977484833948473027314760571741948373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1144808616845557355284888646923253463604049999 : Int) * 7796613684977484833948473027314760571741948373 = (1144808616845557355284888646923253463604049999 : Int) * 7796613684977484833948473027314760571741948373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH4)) = q11EdgeS000G027082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 3 2 q11EdgeS000G027082P04LogH4 q11EdgeS000G027082P04LogH3 q11EdgeS000G027082P04LogH4_exact hBridge32
theorem q11EdgeS000G027082P04LogH2_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 2 4 = q11EdgeS000G027082P04LogH2 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH2 = N3.frac (26819418021495266619506135423526333860368516713572786247644992266592) (130756236152299881335615090882384026639661108880587176380092301016185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P04LogH3 = N3.frac (1144808616845557355284888646923253463604049999) (7796613684977484833948473027314760571741948373) := rfl
  have hInt19 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7796613684977484833948473027314760571741948373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26151247230459976267123018176476805327932221776117435276018460203237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116730566350276037329 : Int) * (1144808616845557355284888646923253463604049999 : Int) * (26151247230459976267123018176476805327932221776117435276018460203237 : Int) = (133634158207058070476623449409905706487258987491070194325306412671 : Int) * 3354180197596323023569 * 7796613684977484833948473027314760571741948373 := rfl
  have hBridge23 : ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH3) = N3.frac (133634158207058070476623449409905706487258987491070194325306412671) (26151247230459976267123018176476805327932221776117435276018460203237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26151247230459976267123018176476805327932221776117435276018460203237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130756236152299881335615090882384026639661108880587176380092301016185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26151247230459976267123018176476805327932221776117435276018460203237 + (133634158207058070476623449409905706487258987491070194325306412671 : Int) * 5) * (130756236152299881335615090882384026639661108880587176380092301016185 : Int) = (26819418021495266619506135423526333860368516713572786247644992266592 : Int) * 5 * 26151247230459976267123018176476805327932221776117435276018460203237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH3)) = N3.frac (26819418021495266619506135423526333860368516713572786247644992266592) (130756236152299881335615090882384026639661108880587176380092301016185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130756236152299881335615090882384026639661108880587176380092301016185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130756236152299881335615090882384026639661108880587176380092301016185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26819418021495266619506135423526333860368516713572786247644992266592 : Int) * 130756236152299881335615090882384026639661108880587176380092301016185 = (26819418021495266619506135423526333860368516713572786247644992266592 : Int) * 130756236152299881335615090882384026639661108880587176380092301016185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH3)) = q11EdgeS000G027082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 2 3 q11EdgeS000G027082P04LogH3 q11EdgeS000G027082P04LogH2 q11EdgeS000G027082P04LogH3_exact hBridge32
theorem q11EdgeS000G027082P04LogH1_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 1 5 = q11EdgeS000G027082P04LogH1 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH1 = N3.frac (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523) (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P04LogH2 = N3.frac (26819418021495266619506135423526333860368516713572786247644992266592) (130756236152299881335615090882384026639661108880587176380092301016185) := rfl
  have hInt19 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130756236152299881335615090882384026639661108880587176380092301016185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116730566350276037329 : Int) * (26819418021495266619506135423526333860368516713572786247644992266592 : Int) * (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) = (3130645854833942106855189163271817398581421268644770454944397790983542200584695711612768 : Int) * 3354180197596323023569 * 130756236152299881335615090882384026639661108880587176380092301016185 := rfl
  have hBridge23 : ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH2) = N3.frac (3130645854833942106855189163271817398581421268644770454944397790983542200584695711612768) (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 + (3130645854833942106855189163271817398581421268644770454944397790983542200584695711612768 : Int) * 3) * (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) = (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523 : Int) * 3 * 438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH2)) = N3.frac (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523) (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523 : Int) * 438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 = (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523 : Int) * 438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH2)) = q11EdgeS000G027082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 1 4 q11EdgeS000G027082P04LogH2 q11EdgeS000G027082P04LogH1 q11EdgeS000G027082P04LogH2_exact hBridge32
theorem q11EdgeS000G027082P04LogH0_exact : hsum (q11EdgeS000G027082P04LogY ^ 2) 0 6 = q11EdgeS000G027082P04LogH0 := by
  have hBridge1 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt2 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge6 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge8 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P04LogH0 = N3.frac (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852) (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P04LogH1 = N3.frac (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523) (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265) := rfl
  have hInt19 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116730566350276037329 : Int) * (149323971859591506131592422717705703846327992309670803804085332153555423803823005846767523 : Int) * (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) = (17430671804842798180738073933590044877490874313664122915565709335563752541110276024692804599099344140332866067 : Int) * 3354180197596323023569 * 438579978014272692074211700663301659343239713123078100047422803087715644809714930405464265 := rfl
  have hBridge23 : ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH1) = N3.frac (17430671804842798180738073933590044877490874313664122915565709335563752541110276024692804599099344140332866067) (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 + (17430671804842798180738073933590044877490874313664122915565709335563752541110276024692804599099344140332866067 : Int) * 1) * (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) = (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852 : Int) * 1 * 1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH1)) = N3.frac (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852) (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852 : Int) * 1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 = (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852 : Int) * 1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P04LogY ^ 2) * q11EdgeS000G027082P04LogH1)) = q11EdgeS000G027082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 0 5 q11EdgeS000G027082P04LogH1 q11EdgeS000G027082P04LogH0 q11EdgeS000G027082P04LogH1_exact hBridge32
theorem q11EdgeS000G027082P04LogP0_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P04LogP0 := by
  have hBridge1 : q11EdgeS000G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P04LogP1_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P04LogP1 := by
  have hBridge1 : q11EdgeS000G027082P04LogP1 = N3.frac (116730566350276037329) (3354180197596323023569) := rfl
  have hBridge2 : q11EdgeS000G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt4 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge8 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge10 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116730566350276037329 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 1 * 3354180197596323023569 := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogP0 * (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116730566350276037329 : Int) * 3354180197596323023569 = (116730566350276037329 : Int) * 3354180197596323023569 := rfl
  have hBridge19 : (q11EdgeS000G027082P04LogP0 * (q11EdgeS000G027082P04LogY ^ 2)) = q11EdgeS000G027082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 0 q11EdgeS000G027082P04LogP0 q11EdgeS000G027082P04LogP1 q11EdgeS000G027082P04LogP0_exact hBridge19
theorem q11EdgeS000G027082P04LogP2_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P04LogP2 := by
  have hBridge1 : q11EdgeS000G027082P04LogP2 = N3.frac (13626025120456196309995898754907001454241) (11250524797947308562696209274624474129497761) := rfl
  have hBridge2 : q11EdgeS000G027082P04LogP1 = N3.frac (116730566350276037329) (3354180197596323023569) := rfl
  have hBridge3 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt4 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge8 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge10 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge9.trans hBridge8
  have hInt11 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11250524797947308562696209274624474129497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116730566350276037329 : Int) * (116730566350276037329 : Int) * (11250524797947308562696209274624474129497761 : Int) = (13626025120456196309995898754907001454241 : Int) * 3354180197596323023569 * 3354180197596323023569 := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogP1 * (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (13626025120456196309995898754907001454241) (11250524797947308562696209274624474129497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11250524797947308562696209274624474129497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11250524797947308562696209274624474129497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13626025120456196309995898754907001454241 : Int) * 11250524797947308562696209274624474129497761 = (13626025120456196309995898754907001454241 : Int) * 11250524797947308562696209274624474129497761 := rfl
  have hBridge19 : (q11EdgeS000G027082P04LogP1 * (q11EdgeS000G027082P04LogY ^ 2)) = q11EdgeS000G027082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 1 q11EdgeS000G027082P04LogP1 q11EdgeS000G027082P04LogP2 q11EdgeS000G027082P04LogP1_exact hBridge19
theorem q11EdgeS000G027082P04LogP3_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P04LogP3 := by
  have hBridge1 : q11EdgeS000G027082P04LogP3 = N3.frac (1590573629413940057211739059528465045227084493715177801362289) (37736287489841235594694109922765952854159050181987641090935729009) := rfl
  have hBridge2 : q11EdgeS000G027082P04LogP2 = N3.frac (13626025120456196309995898754907001454241) (11250524797947308562696209274624474129497761) := rfl
  have hBridge3 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt4 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge8 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge10 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge9.trans hBridge8
  have hInt11 : (11250524797947308562696209274624474129497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37736287489841235594694109922765952854159050181987641090935729009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13626025120456196309995898754907001454241 : Int) * (116730566350276037329 : Int) * (37736287489841235594694109922765952854159050181987641090935729009 : Int) = (1590573629413940057211739059528465045227084493715177801362289 : Int) * 11250524797947308562696209274624474129497761 * 3354180197596323023569 := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogP2 * (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (1590573629413940057211739059528465045227084493715177801362289) (37736287489841235594694109922765952854159050181987641090935729009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37736287489841235594694109922765952854159050181987641090935729009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37736287489841235594694109922765952854159050181987641090935729009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590573629413940057211739059528465045227084493715177801362289 : Int) * 37736287489841235594694109922765952854159050181987641090935729009 = (1590573629413940057211739059528465045227084493715177801362289 : Int) * 37736287489841235594694109922765952854159050181987641090935729009 := rfl
  have hBridge19 : (q11EdgeS000G027082P04LogP2 * (q11EdgeS000G027082P04LogY ^ 2)) = q11EdgeS000G027082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 2 q11EdgeS000G027082P04LogP2 q11EdgeS000G027082P04LogP3 q11EdgeS000G027082P04LogP2_exact hBridge19
theorem q11EdgeS000G027082P04LogP4_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P04LogP4 := by
  have hBridge1 : q11EdgeS000G027082P04LogP4 = N3.frac (185668560583303299159518962135932924312973146801230068946070251469423288816886081) (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121) := rfl
  have hBridge2 : q11EdgeS000G027082P04LogP3 = N3.frac (1590573629413940057211739059528465045227084493715177801362289) (37736287489841235594694109922765952854159050181987641090935729009) := rfl
  have hBridge3 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt4 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge8 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge10 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge9.trans hBridge8
  have hInt11 : (37736287489841235594694109922765952854159050181987641090935729009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1590573629413940057211739059528465045227084493715177801362289 : Int) * (116730566350276037329 : Int) * (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 : Int) = (185668560583303299159518962135932924312973146801230068946070251469423288816886081 : Int) * 37736287489841235594694109922765952854159050181987641090935729009 * 3354180197596323023569 := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogP3 * (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (185668560583303299159518962135932924312973146801230068946070251469423288816886081) (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185668560583303299159518962135932924312973146801230068946070251469423288816886081 : Int) * 126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 = (185668560583303299159518962135932924312973146801230068946070251469423288816886081 : Int) * 126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 := rfl
  have hBridge19 : (q11EdgeS000G027082P04LogP3 * (q11EdgeS000G027082P04LogY ^ 2)) = q11EdgeS000G027082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 3 q11EdgeS000G027082P04LogP3 q11EdgeS000G027082P04LogP4 q11EdgeS000G027082P04LogP3_exact hBridge19
theorem q11EdgeS000G027082P04LogP5_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P04LogP5 := by
  have hBridge1 : q11EdgeS000G027082P04LogP5 = N3.frac (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649) (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849) := rfl
  have hBridge2 : q11EdgeS000G027082P04LogP4 = N3.frac (185668560583303299159518962135932924312973146801230068946070251469423288816886081) (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121) := rfl
  have hBridge3 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt4 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge8 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge10 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge9.trans hBridge8
  have hInt11 : (126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185668560583303299159518962135932924312973146801230068946070251469423288816886081 : Int) * (116730566350276037329 : Int) * (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 : Int) = (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649 : Int) * 126574308229227328159945656757085615972074953282273621947308168279283014375098104013121 * 3354180197596323023569 := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogP4 * (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649) (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649 : Int) * 424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 = (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649 : Int) * 424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 := rfl
  have hBridge19 : (q11EdgeS000G027082P04LogP4 * (q11EdgeS000G027082P04LogY ^ 2)) = q11EdgeS000G027082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 4 q11EdgeS000G027082P04LogP4 q11EdgeS000G027082P04LogP5 q11EdgeS000G027082P04LogP4_exact hBridge19
theorem q11EdgeS000G027082P04LogP6_exact : (q11EdgeS000G027082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P04LogP6 := by
  have hBridge1 : q11EdgeS000G027082P04LogP6 = N3.frac (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521) (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081) := rfl
  have hBridge2 : q11EdgeS000G027082P04LogP5 = N3.frac (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649) (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849) := rfl
  have hBridge3 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hInt4 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge8 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge10 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge9.trans hBridge8
  have hInt11 : (424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21673196230329531918256817168388537499897895137799789092216064503059059288736711608377383153896517649 : Int) * (116730566350276037329 : Int) * (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 : Int) = (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521 : Int) * 424553038186927614914717569155757983803195463180168869083105462469106296684333493568679678850940567568248849 * 3354180197596323023569 := rfl
  have hBridge15 : (q11EdgeS000G027082P04LogP5 * (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521) (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521 : Int) * 1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 = (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521 : Int) * 1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 := rfl
  have hBridge19 : (q11EdgeS000G027082P04LogP5 * (q11EdgeS000G027082P04LogY ^ 2)) = q11EdgeS000G027082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04LogY ^ 2) 5 q11EdgeS000G027082P04LogP5 q11EdgeS000G027082P04LogP6 q11EdgeS000G027082P04LogP5_exact hBridge19
def q11EdgeS000G027082P04LogPositive : QI := ⟨((554577272449 : Rat) / 549755813888), ((1109154546411 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P04LogPositive_exact : logPos q11EdgeS000G027082P04LogArgument q11EdgeS000G027082P04LogK = q11EdgeS000G027082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P04LogArgument q11EdgeS000G027082P04LogK q11EdgeS000G027082P04LogDown q11EdgeS000G027082P04LogUp q11EdgeS000G027082P04LogY q11EdgeS000G027082P04LogH0 q11EdgeS000G027082P04LogP6 q11EdgeS000G027082P04LogPositive
    q11EdgeS000G027082P04LogDown_exact q11EdgeS000G027082P04LogUp_exact q11EdgeS000G027082P04LogY_exact q11EdgeS000G027082P04LogH0_exact q11EdgeS000G027082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04LogDown = N3.frac (23555546295) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G027082P04LogUp = N3.frac (753777481441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P04LogY = N3.frac (-10804192073) (57915284663) := rfl
  have hBridge7 : q11EdgeS000G027082P04LogH0 = N3.frac (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852) (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785) := rfl
  have hBridge8 : q11EdgeS000G027082P04LogP6 = N3.frac (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521) (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (23555546295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23555546294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57915284663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57915284662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10804192073 : Int) * 1 < (0 : Int) * 57915284663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10804192072 rfl
  have hBridge16 : q11EdgeS000G027082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082P04LogY) = N3.frac (10804192073) (57915284663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10804192073) (57915284663))
  have hInt18 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10804192073 : Int) * (1488506949122546983860234451058291458755563154232949254288526136791017070552325831240167891817608410764315127852 : Int) * (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) = (-16082114980315236428592803996045499039610461875614506728595355341970820291269120477598157695964926353397941375612559917196 : Int) * 57915284663 * 1471076277317704185679496377124701413878072279919285131372960427455453318011215555215475087218509066623982261785 := rfl
  have hBridge22 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0) = N3.frac (-16082114980315236428592803996045499039610461875614506728595355341970820291269120477598157695964926353397941375612559917196) (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16082114980315236428592803996045499039610461875614506728595355341970820291269120477598157695964926353397941375612559917196 : Int) * (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) = (-32164229960630472857185607992090998079220923751229013457190710683941640582538240955196315391929852706795882751225119834392 : Int) * 1 * 85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) = N3.frac (-32164229960630472857185607992090998079220923751229013457190710683941640582538240955196315391929852706795882751225119834392) (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82472951863386057052060876976114707648422112584080707967899724559016125905520816094446037759970302710010314449152959039317707031074158943703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10804192073 : Int) * (2529924470587033919146833205594933157358497681733968826391493926727993955408780657137826861741909501330351701824231319521 : Int) * (82472951863386057052060876976114707648422112584080707967899724559016125905520816094446037759970302710010314449152959039317707031074158943703 : Int) = (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * 57915284663 * 1424027393515948141616421307446707518713972423526697912241939601688047838742275683363950346676556448613001518195662348398284122081 := rfl
  have hBridge32 : ((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) = N3.frac (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033) (82472951863386057052060876976114707648422112584080707967899724559016125905520816094446037759970302710010314449152959039317707031074158943703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57915284663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10804192073 : Int) * (-10804192073 : Int) * (3354180197596323023569 : Int) = (116730566350276037329 : Int) * 57915284663 * 57915284663 := rfl
  have hBridge37 : (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) = N3.frac (116730566350276037329) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082P04LogY ^ 2) = (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogY) := pow_two q11EdgeS000G027082P04LogY
  have hBridge39 : (q11EdgeS000G027082P04LogY ^ 2) = N3.frac (116730566350276037329) (3354180197596323023569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3354180197596323023569 - (116730566350276037329 : Int) * 1) * (3354180197596323023569 : Int) = (3237449631246046986240 : Int) * 1 * 3354180197596323023569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2)) = N3.frac (3237449631246046986240) (3354180197596323023569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (82472951863386057052060876976114707648422112584080707967899724559016125905520816094446037759970302710010314449152959039317707031074158943703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3354180197596323023569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79602767850466565394545723135380214222203873543291905998782928570327049613486212185664455231295117544877086485045035221969165572299953274880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3237449631246046986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * 3354180197596323023569 * (79602767850466565394545723135380214222203873543291905998782928570327049613486212185664455231295117544877086485045035221969165572299953274880 : Int) = (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * 82472951863386057052060876976114707648422112584080707967899724559016125905520816094446037759970302710010314449152959039317707031074158943703 * (3237449631246046986240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))) = N3.frac (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033) (79602767850466565394545723135380214222203873543291905998782928570327049613486212185664455231295117544877086485045035221969165572299953274880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (79602767850466565394545723135380214222203873543291905998782928570327049613486212185664455231295117544877086485045035221969165572299953274880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * (39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 : Int) = (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * 1 * 79602767850466565394545723135380214222203873543291905998782928570327049613486212185664455231295117544877086485045035221969165572299953274880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2)))) = N3.frac (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033) (39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G027082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G027082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753777481441 : Int) * 34359738368 - (23555546295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G027082P04LogUp - q11EdgeS000G027082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753777481440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23555546295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (753777481440 : Int) = (1 : Int) * 1099511627776 * (23555546295 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082P04LogUp - q11EdgeS000G027082P04LogDown) / q11EdgeS000G027082P04LogDown) = N3.frac (1) (753777481440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32164229960630472857185607992090998079220923751229013457190710683941640582538240955196315391929852706795882751225119834392 : Int) * 39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 - (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * 85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455) * (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) = (-3471002487159311493483407264110422581611309724942180347193848782593882542107051747876169755543949881347363244397789006161394672262624323900159 : Int) * 85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 * 39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) = N3.frac (-3471002487159311493483407264110422581611309724942180347193848782593882542107051747876169755543949881347363244397789006161394672262624323900159) (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3471002487159311493483407264110422581611309724942180347193848782593882542107051747876169755543949881347363244397789006161394672262624323900159 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640) * (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 : Int) = (884509448052818450521204411107281256693394733294322030788246773033513823510413394175438847946564202281468108503223071819234541082100919618195285004026590001 : Int) * 9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogK : Rat) * L2.lo)) = N3.frac (884509448052818450521204411107281256693394733294322030788246773033513823510413394175438847946564202281468108503223071819234541082100919618195285004026590001) (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32164229960630472857185607992090998079220923751229013457190710683941640582538240955196315391929852706795882751225119834392 : Int) * 39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 + (27333789910405153525828338242941956067697542272179022888928091877782235120219463450444239848078405606156768811151419661687118357033 : Int) * 85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455) * (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) = (-3471002474531100554876226335177730313372126021665915817447140207909104094571659122334777641438711071535139854353361815409438788563175642950913 : Int) * 85197801361841168003254640763654283833627134865214817046928355177116739664327413906957833979044705475974365073940861503455 * 39801383925233282697272861567690107111101936771645952999391464285163524806743106092832227615647558772438543242522517610984582786149976637440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) = N3.frac (-3471002474531100554876226335177730313372126021665915817447140207909104094571659122334777641438711071535139854353361815409438788563175642950913) (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753777481440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3471002474531100554876226335177730313372126021665915817447140207909104094571659122334777641438711071535139854353361815409438788563175642950913 : Int) * 753777481440 + (1 : Int) * 9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640) * (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) = (-3471002474518903162524885932547049636584121901182058149136997574334731408480299499520363232753156422075440035708653081685207434496662155750657 : Int) * 9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 * 753777481440 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogUp - q11EdgeS000G027082P04LogDown) / q11EdgeS000G027082P04LogDown)) = N3.frac (-3471002474518903162524885932547049636584121901182058149136997574334731408480299499520363232753156422075440035708653081685207434496662155750657) (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3471002474518903162524885932547049636584121901182058149136997574334731408480299499520363232753156422075440035708653081685207434496662155750657 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640) * (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 : Int) = (884509449258301727935231584238921759778848518790499229917559317193179080383779855438671276616637594604658005835182328623610556243997393625399042981245340879 : Int) * 9194119686728888303070031022136414742664547394250215142859428249872774230357657507444244579214586076433303489022701568137438623600644603248640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogUp - q11EdgeS000G027082P04LogDown) / q11EdgeS000G027082P04LogDown)) + ((q11EdgeS000G027082P04LogK : Rat) * L2.hi)) = N3.frac (884509449258301727935231584238921759778848518790499229917559317193179080383779855438671276616637594604658005835182328623610556243997393625399042981245340879) (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109154544898 : Int) * 876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 ≤ (884509448052818450521204411107281256693394733294322030788246773033513823510413394175438847946564202281468108503223071819234541082100919618195285004026590001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834426496531451285356375521589069448814456557294748263702104164369199449650244582200448119377061163104386935384314739743071474881188770225518686386075467776 rfl
  have hInt115 : (884509448052818450521204411107281256693394733294322030788246773033513823510413394175438847946564202281468108503223071819234541082100919618195285004026590001 : Int) * 1099511627776 < ((1109154544898 : Int)+1) * 876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42393084188390509904056819236623180300128116992114600111241577844314328116713416785247202584779092292771066422202057145035693659827293774481313613924532223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogK : Rat) * L2.lo))) = N3.frac (1109154544898) 1099511627776 := root129_rdn_cert (1109154544898 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109154546411 : Int)-1) * 876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 < (884509449258301727935231584238921759778848518790499229917559317193179080383779855438671276616637594604658005835182328623610556243997393625399042981245340879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526101054375049877048497269880656346085361075565023522772770565644697590511286982291327763731381290822330080221594275554280947720377485861652589485284655103 rfl
  have hInt119 : (884509449258301727935231584238921759778848518790499229917559317193179080383779855438671276616637594604658005835182328623610556243997393625399042981245340879 : Int) * 1099511627776 ≤ (1109154546411 : Int) * 876819580719841795260432340825692629114584674286862863813345742213513777766957998985695321961840255397158001806516796888107168541016064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350718526344791918211935070945036283029223598721839341040575176568816187255671016694367558230458964574827921584922521333826220820638578138347410514715344896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogUp - q11EdgeS000G027082P04LogDown) / q11EdgeS000G027082P04LogDown)) + ((q11EdgeS000G027082P04LogK : Rat) * L2.hi))) = N3.frac (1109154546411) 1099511627776 := root129_rup_cert (1109154546411 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082P04LogPositive.lo = N3.frac (554577272449) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G027082P04LogPositive.hi = N3.frac (1109154546411) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109154544898 : Int) * 549755813888 = (554577272449 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogK : Rat) * L2.lo))) = q11EdgeS000G027082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109154546411 : Int) * 1099511627776 = (1109154546411 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082P04LogY * q11EdgeS000G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P04LogY) * q11EdgeS000G027082P04LogP6) / ((1 : Rat) - (q11EdgeS000G027082P04LogY ^ 2))))) + ((q11EdgeS000G027082P04LogUp - q11EdgeS000G027082P04LogDown) / q11EdgeS000G027082P04LogDown)) + ((q11EdgeS000G027082P04LogK : Rat) * L2.hi))) = q11EdgeS000G027082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082P04LogValue : QI := ⟨((554577272449 : Rat) / 549755813888), ((1109154546411 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P04LogValue_exact : logI q11EdgeS000G027082P04LogArgument = q11EdgeS000G027082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P04LogArgument q11EdgeS000G027082P04LogK q11EdgeS000G027082P04LogPositive q11EdgeS000G027082P04LogValue q11EdgeS000G027082P04LogK_exact q11EdgeS000G027082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04LogArgument = N3.frac (268033955690847472242741181011033591843961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (268033955690847472242741181011033591843961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268033955690847472242741181011033591843960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P04LogPositive.lo = N3.frac (554577272449) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G027082P04LogPositive.hi = N3.frac (1109154546411) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082P04LogValue.lo = N3.frac (554577272449) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G027082P04LogValue.hi = N3.frac (1109154546411) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554577272449 : Int) * 549755813888 = (554577272449 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G027082P04LogPositive.lo = q11EdgeS000G027082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109154546411 : Int) * 1099511627776 = (1109154546411 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082P04LogPositive.hi = q11EdgeS000G027082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P04AtanMagnitude : Rat := ((517499811891581342219 : Rat) / 15096369862500000000)
def q11EdgeS000G027082P04AtanReduced : Rat := ((15096369862500000000 : Rat) / 517499811891581342219)
def q11EdgeS000G027082P04AtanRatio : Rat := ((15096369862500000000 : Rat) / 517499811891581342219)
def q11EdgeS000G027082P04AtanDown : Rat := ((32074667119 : Rat) / 1099511627776)
def q11EdgeS000G027082P04AtanUp : Rat := ((2004666695 : Rat) / 68719476736)
def q11EdgeS000G027082P04AtanIndex : Nat := 0
theorem q11EdgeS000G027082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P04AtanArgument = q11EdgeS000G027082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P04AtanArgument = N3.frac (517499811891581342219) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (517499811891581342219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517499811891581342219 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P04AtanMagnitude = N3.frac (517499811891581342219) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517499811891581342219 : Int) * 15096369862500000000 = (517499811891581342219 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082P04AtanArgument = q11EdgeS000G027082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P04AtanMagnitude = q11EdgeS000G027082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P04AtanMagnitude = N3.frac (517499811891581342219) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (517499811891581342219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502403442029081342218 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (517499811891581342219 : Int) = (15096369862500000000 : Int) * 1 * (517499811891581342219 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P04AtanMagnitude) = N3.frac (15096369862500000000) (517499811891581342219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P04AtanReduced = N3.frac (15096369862500000000) (517499811891581342219) := rfl
  have hInt14 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 517499811891581342219 = (15096369862500000000 : Int) * 517499811891581342219 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P04AtanMagnitude) = q11EdgeS000G027082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P04AtanIndex_exact : atIdx q11EdgeS000G027082P04AtanReduced = q11EdgeS000G027082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P04AtanReduced = N3.frac (15096369862500000000) (517499811891581342219) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517499811891581342219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517499811891581342218 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 517499811891581342219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396728852991581342218 rfl
  have hBridge13 : q11EdgeS000G027082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P04AtanIndex]
theorem q11EdgeS000G027082P04AtanRatio_exact : (q11EdgeS000G027082P04AtanReduced - (q11EdgeS000G027082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P04AtanReduced * ((q11EdgeS000G027082P04AtanIndex : Rat) / 4)) = q11EdgeS000G027082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P04AtanReduced = N3.frac (15096369862500000000) (517499811891581342219) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 517499811891581342219) * (517499811891581342219 : Int) = (15096369862500000000 : Int) * 517499811891581342219 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P04AtanReduced - ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (517499811891581342219) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517499811891581342219 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P04AtanReduced * ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P04AtanReduced * ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (517499811891581342219 : Int) = (15096369862500000000 : Int) * 517499811891581342219 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P04AtanReduced - ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P04AtanReduced * ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (517499811891581342219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P04AtanRatio = N3.frac (15096369862500000000) (517499811891581342219) := rfl
  have hInt35 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517499811891581342219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 517499811891581342219 = (15096369862500000000 : Int) * 517499811891581342219 := rfl
  have hBridge38 : ((q11EdgeS000G027082P04AtanReduced - ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P04AtanReduced * ((q11EdgeS000G027082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P04AtanDown_exact : rdn q11EdgeS000G027082P04AtanRatio = q11EdgeS000G027082P04AtanDown := by
  have hBridge1 : q11EdgeS000G027082P04AtanRatio = N3.frac (15096369862500000000) (517499811891581342219) := rfl
  have hInt2 : 0 < (517499811891581342219 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32074667119 : Int) * 517499811891581342219 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458335030614354202939 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((32074667119 : Int)+1) * 517499811891581342219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59164781277227139279 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P04AtanRatio) = N3.frac (32074667119) 1099511627776 := root129_rdn_cert (32074667119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32074667119 : Int) * 1099511627776 = (32074667119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P04AtanRatio) = q11EdgeS000G027082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P04AtanUp_exact : rup q11EdgeS000G027082P04AtanRatio = q11EdgeS000G027082P04AtanUp := by
  have hBridge1 : q11EdgeS000G027082P04AtanRatio = N3.frac (15096369862500000000) (517499811891581342219) := rfl
  have hInt2 : 0 < (517499811891581342219 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32074667120 : Int)-1) * 517499811891581342219 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458335030614354202938 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (32074667120 : Int) * 517499811891581342219 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59164781277227139280 rfl
  have hBridge5 : (rup q11EdgeS000G027082P04AtanRatio) = N3.frac (32074667120) 1099511627776 := root129_rup_cert (32074667120 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P04AtanUp = N3.frac (2004666695) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32074667120 : Int) * 68719476736 = (2004666695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P04AtanRatio) = q11EdgeS000G027082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P04AtanH0 : Rat := ((813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G027082P04AtanH1 : Rat := ((224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G027082P04AtanH2 : Rat := ((111243749187851290017634441913529418335373104012893600946326342249457333263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G027082P04AtanH3 : Rat := ((13144814730632393807357696839666360124197544978525 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G027082P04AtanH4 : Rat := ((1208084087029433543993317 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G027082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P04AtanP1 : Rat := ((1028784270794659760161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082P04AtanP2 : Rat := ((1058397075834499823142703069359138042745921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082P04AtanP3 : Rat := ((1088862263873596107804742241425377537509762316484834547721053281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082P04AtanP4 : Rat := ((1120204370135019969500898427231670359190894515374743979861938361610468979409762138241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082P04AtanP5 : Rat := ((1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082P04AtanP6 : Rat := ((1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082P04AtanH6_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 6 0 = q11EdgeS000G027082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P04AtanH5_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 5 1 = q11EdgeS000G027082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1028784270794659760161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH6)) = q11EdgeS000G027082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P04AtanDown ^ 2) 5 0 q11EdgeS000G027082P04AtanH6 q11EdgeS000G027082P04AtanH5 q11EdgeS000G027082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_20bc44fd5bf142ee : q11EdgeS000G027082P04AtanH4 = N3.frac (1208084087029433543993317) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanH4_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 4 2 = q11EdgeS000G027082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH4 = N3.frac (1208084087029433543993317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20bc44fd5bf142ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1028784270794659760161 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-93525842799514523651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH5) = N3.frac (-93525842799514523651) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-93525842799514523651 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208084087029433543993317 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH5)) = N3.frac (1208084087029433543993317) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208084087029433543993317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208084087029433543993317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH5)) = q11EdgeS000G027082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P04AtanDown ^ 2) 4 1 q11EdgeS000G027082P04AtanH5 q11EdgeS000G027082P04AtanH4 q11EdgeS000G027082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_31d13cae932b0fac : q11EdgeS000G027082P04AtanH3 = N3.frac (13144814730632393807357696839666360124197544978525) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanH3_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 3 3 = q11EdgeS000G027082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH3 = N3.frac (13144814730632393807357696839666360124197544978525) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31d13cae932b0fac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P04AtanH4 = N3.frac (1208084087029433543993317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20bc44fd5bf142ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1028784270794659760161 : Int) * (1208084087029433543993317 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1242857906533208067923807825741007529406844037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH4) = N3.frac (-1242857906533208067923807825741007529406844037) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1242857906533208067923807825741007529406844037 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13144814730632393807357696839666360124197544978525 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH4)) = N3.frac (13144814730632393807357696839666360124197544978525) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13144814730632393807357696839666360124197544978525 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13144814730632393807357696839666360124197544978525 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH4)) = q11EdgeS000G027082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P04AtanDown ^ 2) 3 2 q11EdgeS000G027082P04AtanH4 q11EdgeS000G027082P04AtanH3 q11EdgeS000G027082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02554a8c96ece117 : q11EdgeS000G027082P04AtanH2 = N3.frac (111243749187851290017634441913529418335373104012893600946326342249457333263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanH2_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 2 4 = q11EdgeS000G027082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH2 = N3.frac (111243749187851290017634441913529418335373104012893600946326342249457333263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02554a8c96ece117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P04AtanH3 = N3.frac (13144814730632393807357696839666360124197544978525) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31d13cae932b0fac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1028784270794659760161 : Int) * (13144814730632393807357696839666360124197544978525 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-13523178637384549222660126654889632351676298054078683066969686395542525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH3) = N3.frac (-13523178637384549222660126654889632351676298054078683066969686395542525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-13523178637384549222660126654889632351676298054078683066969686395542525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111243749187851290017634441913529418335373104012893600946326342249457333263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH3)) = N3.frac (111243749187851290017634441913529418335373104012893600946326342249457333263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111243749187851290017634441913529418335373104012893600946326342249457333263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111243749187851290017634441913529418335373104012893600946326342249457333263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH3)) = q11EdgeS000G027082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P04AtanDown ^ 2) 2 3 q11EdgeS000G027082P04AtanH3 q11EdgeS000G027082P04AtanH2 q11EdgeS000G027082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc6650b59d4c7162 : q11EdgeS000G027082P04AtanH1 = N3.frac (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanH1_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 1 5 = q11EdgeS000G027082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH1 = N3.frac (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc6650b59d4c7162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P04AtanH2 = N3.frac (111243749187851290017634441913529418335373104012893600946326342249457333263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02554a8c96ece117
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1028784270794659760161 : Int) * (111243749187851290017634441913529418335373104012893600946326342249457333263 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-114445819388687613318378681111215604837259807464944240534573790772497454263112338693178227535343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH2) = N3.frac (-114445819388687613318378681111215604837259807464944240534573790772497454263112338693178227535343) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-114445819388687613318378681111215604837259807464944240534573790772497454263112338693178227535343 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH2)) = N3.frac (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH2)) = q11EdgeS000G027082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P04AtanDown ^ 2) 1 4 q11EdgeS000G027082P04AtanH2 q11EdgeS000G027082P04AtanH1 q11EdgeS000G027082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_04a4c237a4b4d8dc : q11EdgeS000G027082P04AtanH0 = N3.frac (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanH0_exact : hsum (-q11EdgeS000G027082P04AtanDown ^ 2) 0 6 = q11EdgeS000G027082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge8 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (-1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P04AtanH0 = N3.frac (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04a4c237a4b4d8dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P04AtanH1 = N3.frac (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc6650b59d4c7162
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1028784270794659760161 : Int) * (224164192952306871038158900466691756428446715039983596603904795030560573752704145413717840900805137 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-230616595784712432945140751211483846876126103098852841775564350107648046094020024969131984856766442850355556360216747057 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH1) = N3.frac (-230616595784712432945140751211483846876126103098852841775564350107648046094020024969131984856766442850355556360216747057) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-230616595784712432945140751211483846876126103098852841775564350107648046094020024969131984856766442850355556360216747057 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH1)) = N3.frac (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P04AtanDown ^ 2)) * q11EdgeS000G027082P04AtanH1)) = q11EdgeS000G027082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P04AtanDown ^ 2) 0 5 q11EdgeS000G027082P04AtanH1 q11EdgeS000G027082P04AtanH0 q11EdgeS000G027082P04AtanH1_exact hBridge33
theorem q11EdgeS000G027082P04AtanP0_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7c6dede70a84227 : q11EdgeS000G027082P04AtanP1 = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanP1_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP1 = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7c6dede70a84227
  have hBridge2 : q11EdgeS000G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge10 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1028784270794659760161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04AtanP0 * (q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1028784270794659760161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1028784270794659760161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P04AtanP0 * (q11EdgeS000G027082P04AtanDown ^ 2)) = q11EdgeS000G027082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04AtanDown ^ 2) 0 q11EdgeS000G027082P04AtanP0 q11EdgeS000G027082P04AtanP1 q11EdgeS000G027082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_86bd06b95b61ccea : q11EdgeS000G027082P04AtanP2 = N3.frac (1058397075834499823142703069359138042745921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanP2_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP2 = N3.frac (1058397075834499823142703069359138042745921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86bd06b95b61ccea
  have hBridge2 : q11EdgeS000G027082P04AtanP1 = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7c6dede70a84227
  have hBridge3 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge10 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1028784270794659760161 : Int) * (1028784270794659760161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1058397075834499823142703069359138042745921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04AtanP1 * (q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (1058397075834499823142703069359138042745921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1058397075834499823142703069359138042745921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1058397075834499823142703069359138042745921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P04AtanP1 * (q11EdgeS000G027082P04AtanDown ^ 2)) = q11EdgeS000G027082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04AtanDown ^ 2) 1 q11EdgeS000G027082P04AtanP1 q11EdgeS000G027082P04AtanP2 q11EdgeS000G027082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_384723ea363a8ed1 : q11EdgeS000G027082P04AtanP3 = N3.frac (1088862263873596107804742241425377537509762316484834547721053281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanP3_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP3 = N3.frac (1088862263873596107804742241425377537509762316484834547721053281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_384723ea363a8ed1
  have hBridge2 : q11EdgeS000G027082P04AtanP2 = N3.frac (1058397075834499823142703069359138042745921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86bd06b95b61ccea
  have hBridge3 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge10 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1058397075834499823142703069359138042745921 : Int) * (1028784270794659760161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1088862263873596107804742241425377537509762316484834547721053281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04AtanP2 * (q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (1088862263873596107804742241425377537509762316484834547721053281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1088862263873596107804742241425377537509762316484834547721053281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1088862263873596107804742241425377537509762316484834547721053281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P04AtanP2 * (q11EdgeS000G027082P04AtanDown ^ 2)) = q11EdgeS000G027082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04AtanDown ^ 2) 2 q11EdgeS000G027082P04AtanP2 q11EdgeS000G027082P04AtanP3 q11EdgeS000G027082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e95e2a74139d3873 : q11EdgeS000G027082P04AtanP4 = N3.frac (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanP4_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP4 = N3.frac (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e95e2a74139d3873
  have hBridge2 : q11EdgeS000G027082P04AtanP3 = N3.frac (1088862263873596107804742241425377537509762316484834547721053281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_384723ea363a8ed1
  have hBridge3 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge10 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1088862263873596107804742241425377537509762316484834547721053281 : Int) * (1028784270794659760161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04AtanP3 * (q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P04AtanP3 * (q11EdgeS000G027082P04AtanDown ^ 2)) = q11EdgeS000G027082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04AtanDown ^ 2) 3 q11EdgeS000G027082P04AtanP3 q11EdgeS000G027082P04AtanP4 q11EdgeS000G027082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ffc45bf4a2d8144 : q11EdgeS000G027082P04AtanP5 = N3.frac (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanP5_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP5 = N3.frac (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ffc45bf4a2d8144
  have hBridge2 : q11EdgeS000G027082P04AtanP4 = N3.frac (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e95e2a74139d3873
  have hBridge3 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge10 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1120204370135019969500898427231670359190894515374743979861938361610468979409762138241 : Int) * (1028784270794659760161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04AtanP4 * (q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P04AtanP4 * (q11EdgeS000G027082P04AtanDown ^ 2)) = q11EdgeS000G027082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04AtanDown ^ 2) 4 q11EdgeS000G027082P04AtanP4 q11EdgeS000G027082P04AtanP5 q11EdgeS000G027082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3c7ebe32dcd112d : q11EdgeS000G027082P04AtanP6 = N3.frac (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanP6_exact : (q11EdgeS000G027082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P04AtanP6 = N3.frac (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a3c7ebe32dcd112d
  have hBridge2 : q11EdgeS000G027082P04AtanP5 = N3.frac (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ffc45bf4a2d8144
  have hBridge3 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32074667119 : Int) * (32074667119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1028784270794659760161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P04AtanDown ^ 2) = (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanDown) := pow_two q11EdgeS000G027082P04AtanDown
  have hBridge10 : (q11EdgeS000G027082P04AtanDown ^ 2) = N3.frac (1028784270794659760161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1152448636070347656861203092954211590418783483464858719361903336208288905669657741148398297186651586416801 : Int) * (1028784270794659760161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P04AtanP5 * (q11EdgeS000G027082P04AtanDown ^ 2)) = N3.frac (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P04AtanP5 * (q11EdgeS000G027082P04AtanDown ^ 2)) = q11EdgeS000G027082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P04AtanDown ^ 2) 5 q11EdgeS000G027082P04AtanP5 q11EdgeS000G027082P04AtanP6 q11EdgeS000G027082P04AtanP5_exact hBridge19
def q11EdgeS000G027082P04AtanSeries : QI := ⟨((409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Rat) / (4095 * 2 ^ 520)), ((409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G027082P04AtanShifted : QI := ⟨((409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Rat) / (4095 * 2 ^ 520)), ((409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G027082P04AtanPositive : QI := ⟨((413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687 : Rat) / (78105926513671875 * 2 ^ 520)), ((413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G027082P04AtanValue : QI := ⟨((1695043252827 : Rat) / 1099511627776), ((1695043252829 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6de60253ebe17835 : q11EdgeS000G027082P04AtanSeries.lo = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e85567c323501b16 : q11EdgeS000G027082P04AtanSeries.hi = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanSeries_exact : atser q11EdgeS000G027082P04AtanRatio = q11EdgeS000G027082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P04AtanRatio q11EdgeS000G027082P04AtanDown q11EdgeS000G027082P04AtanUp q11EdgeS000G027082P04AtanH0 q11EdgeS000G027082P04AtanP6 q11EdgeS000G027082P04AtanSeries
    q11EdgeS000G027082P04AtanDown_exact q11EdgeS000G027082P04AtanUp_exact q11EdgeS000G027082P04AtanH0_exact q11EdgeS000G027082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04AtanDown = N3.frac (32074667119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P04AtanUp = N3.frac (2004666695) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G027082P04AtanH0 = N3.frac (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04a4c237a4b4d8dc
  have hBridge7 : q11EdgeS000G027082P04AtanP6 = N3.frac (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a3c7ebe32dcd112d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32074667119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32074667119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (32074667119 : Int) * (813178095001591493308669398429737256566981198638106553699882132960196352889210956283369154298386650459459143615055243666383 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (26082416705638604923097686871455803815018218673048883858376017244233996095799295309356727059913299812240560436233711217394667815760577 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanH0) = N3.frac (26082416705638604923097686871455803815018218673048883858376017244233996095799295309356727059913299812240560436233711217394667815760577) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32074667119 : Int) * (1185621029687932839547697357831852690387432331721488596771443328751488781880202309296851277516355617627795883232915248040864961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) = N3.frac (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) / (13 : Rat)) = N3.frac (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((26082416705638604923097686871455803815018218673048883858376017244233996095799295309356727059913299812240560436233711217394667815760577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanH0) - ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) / (13 : Rat))) = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((26082416705638604923097686871455803815018218673048883858376017244233996095799295309356727059913299812240560436233711217394667815760577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38028399856526462279720831275412502619221463181104730960598462894877284554470288007071583681186995513437201396374350124850060532905917359 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (409912190914127806186411923106769014712707421477914548503797470225325367984904983126295477992854181552055932439831146561977627140629529573998747383432573874261 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanH0) + ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) / (13 : Rat))) = N3.frac (409912190914127806186411923106769014712707421477914548503797470225325367984904983126295477992854181552055932439831146561977627140629529573998747383432573874261) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2004666695 : Int) * 1099511627776 - (32074667119 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082P04AtanUp - q11EdgeS000G027082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((409912190914127806186411923106769014712707421477914548503797470225325367984904983126295477992854181552055932439831146561977627140629529573998747383432573874261 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanH0) + ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P04AtanUp - q11EdgeS000G027082P04AtanDown)) = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P04AtanSeries.lo = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6de60253ebe17835
  have hBridge52 : q11EdgeS000G027082P04AtanSeries.hi = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e85567c323501b16
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanH0) - ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) / (13 : Rat))) = q11EdgeS000G027082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanH0) + ((q11EdgeS000G027082P04AtanDown * q11EdgeS000G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P04AtanUp - q11EdgeS000G027082P04AtanDown)) = q11EdgeS000G027082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f3a847b3b91b9510 : q11EdgeS000G027082P04AtanShifted.lo = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ef9163a62880375 : q11EdgeS000G027082P04AtanShifted.hi = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanShifted_exact : atanS q11EdgeS000G027082P04AtanReduced = q11EdgeS000G027082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P04AtanReduced q11EdgeS000G027082P04AtanRatio q11EdgeS000G027082P04AtanIndex q11EdgeS000G027082P04AtanSeries q11EdgeS000G027082P04AtanShifted
    q11EdgeS000G027082P04AtanIndex_exact q11EdgeS000G027082P04AtanRatio_exact q11EdgeS000G027082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04AtanSeries.lo = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6de60253ebe17835
  have hBridge5 : q11EdgeS000G027082P04AtanSeries.hi = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e85567c323501b16
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P04AtanSeries.lo) = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P04AtanSeries.hi) = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P04AtanShifted.lo = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3a847b3b91b9510
  have hBridge17 : q11EdgeS000G027082P04AtanShifted.hi = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef9163a62880375
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P04AtanSeries.lo) = q11EdgeS000G027082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P04AtanSeries.hi) = q11EdgeS000G027082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8d3f38a7ecd8d02 : q11EdgeS000G027082P04AtanPositive.lo = N3.frac (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cb38b68cec3c49e : q11EdgeS000G027082P04AtanPositive.hi = N3.frac (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P04AtanPositive_exact : atanP q11EdgeS000G027082P04AtanMagnitude = q11EdgeS000G027082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P04AtanMagnitude q11EdgeS000G027082P04AtanReduced q11EdgeS000G027082P04AtanShifted q11EdgeS000G027082P04AtanPositive
    q11EdgeS000G027082P04AtanReduced_exact q11EdgeS000G027082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04AtanMagnitude = N3.frac (517499811891581342219) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (517499811891581342219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502403442029081342218 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P04AtanShifted.lo = N3.frac (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3a847b3b91b9510
  have hBridge24 : q11EdgeS000G027082P04AtanShifted.hi = N3.frac (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef9163a62880375
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (409912190926911366499955911294276655368710437499955057898010527088093615734570880396762418207246835044100932061730637844919787261386389034405432911761832144981 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P04AtanShifted.hi) = N3.frac (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (409912190914127806162454031197157343476483297774404671853687948421229387479727951502522788723537900107600834720683339388512190260913688995343209247701845938091 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P04AtanShifted.lo) = N3.frac (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P04AtanPositive.lo = N3.frac (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d3f38a7ecd8d02
  have hBridge46 : q11EdgeS000G027082P04AtanPositive.hi = N3.frac (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cb38b68cec3c49e
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P04AtanShifted.hi) = q11EdgeS000G027082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P04AtanShifted.lo) = q11EdgeS000G027082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P04AtanValue_exact : atanI q11EdgeS000G027082P04AtanArgument = q11EdgeS000G027082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P04AtanArgument q11EdgeS000G027082P04AtanMagnitude q11EdgeS000G027082P04AtanPositive q11EdgeS000G027082P04AtanValue
    q11EdgeS000G027082P04AtanMagnitude_exact q11EdgeS000G027082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04AtanArgument = N3.frac (517499811891581342219) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (517499811891581342219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517499811891581342219 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P04AtanPositive.lo = N3.frac (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d3f38a7ecd8d02
  have hBridge10 : q11EdgeS000G027082P04AtanPositive.hi = N3.frac (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cb38b68cec3c49e
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1695043252827 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92869284348245810887397892081428503032677029855589114233485163215292446324089237517992023184974919815865302291582594011944648945572291317046703368404266443646613522703450112 rfl
  have hInt13 : (413297417766269190106710677571884219975344145706376739132203668441359142437992958617631442853535488491474196940848976563451745186586883089512101409275924133139865930610218687 : Int) * 1099511627776 < ((1695043252827 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175221406438448208266682344088751867533865953715337892025196399831780911601453608526947797376516630654792317138464575803710244365535722374020903041165627956353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P04AtanPositive.lo) = N3.frac (1695043252827) 1099511627776 := root129_rdn_cert (1695043252827 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1695043252829 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92869286324523379320008382654059852881236135186606728894227989303030194150308657411223232139511619502562568188370563167184439200021510401066311474471334416898041201645584383 rfl
  have hInt17 : (413297417766513017171373234146566578313687848960240000337993585863693457115870742365450420740188290744627135815328631628282290001428019741947733352334073191442196455333849409 : Int) * 1099511627776 ≤ (1695043252829 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175221404462170639834071853516120517685306848384320277364453573744043163775234188633716588421979930968095051241676606648470454111086503290001294935098559983101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G027082P04AtanPositive.hi) = N3.frac (1695043252829) 1099511627776 := root129_rup_cert (1695043252829 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P04AtanValue.lo = N3.frac (1695043252827) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G027082P04AtanValue.hi = N3.frac (1695043252829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695043252827 : Int) * 1099511627776 = (1695043252827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P04AtanPositive.lo) = q11EdgeS000G027082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695043252829 : Int) * 1099511627776 = (1695043252829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P04AtanPositive.hi) = q11EdgeS000G027082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P04 : EV := ⟨⟨((-820161181271 : Rat) / 1099511627776), ((-820161180017 : Rat) / 1099511627776)⟩, ⟨((554577272449 : Rat) / 1099511627776), ((1109154546411 : Rat) / 2199023255552)⟩, ⟨((1695043252827 : Rat) / 1099511627776), ((1695043252829 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082P04AtU_exact : edge q11EdgeS000G027082P04U q11EdgeS000G027082Y = q11EdgeS000G027082P04 := by
  refine q11Edge082_exact q11EdgeS000G027082P04U q11EdgeS000G027082Y q11EdgeS000G027082P04LogArgument q11EdgeS000G027082P04AtanArgument q11EdgeS000G027082P04LogValue q11EdgeS000G027082P04AtanValue q11EdgeS000G027082P04
    q11EdgeS000G027082P04LogArgument_exact q11EdgeS000G027082P04AtanArgument_exact q11EdgeS000G027082P04LogValue_exact q11EdgeS000G027082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P04U = N3.frac (517499811891581342219) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (517499811891581342219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517499811891581342219 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P04LogValue.lo = N3.frac (554577272449) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G027082P04LogValue.hi = N3.frac (1109154546411) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554577272449 : Int) * (1099511627776 : Int) = (554577272449 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) = N3.frac (554577272449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109154546411 : Int) * (2199023255552 : Int) = (1109154546411 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) = N3.frac (1109154546411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P04AtanValue.lo = N3.frac (1695043252827) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G027082P04AtanValue.hi = N3.frac (1695043252829) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554577272449 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544934355327 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544934355327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517499811891581342219 : Int) * (-544934355327 : Int) * (343750289457455672946096865280000 : Int) = (-282003426374982647140692132650613 : Int) * 312639066994466405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) - (1 : Rat))) = N3.frac (-282003426374982647140692132650613) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (1695043252827 : Int) * (2148439309109097955913105408 : Int) = (159931249235071817039296875 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.lo) = N3.frac (159931249235071817039296875) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-282003426374982647140692132650613 : Int) * 2148439309109097955913105408 + (159931249235071817039296875 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-256414426497371156414404632650613 : Int) * 343750289457455672946096865280000 * 2148439309109097955913105408 := rfl
  have hBridge57 : ((q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.lo)) = N3.frac (-256414426497371156414404632650613) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109154546411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089868709141 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089868709141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517499811891581342219 : Int) * (-1089868709141 : Int) * (687500578914911345892193730560000 : Int) = (-564006851966988078889421694523879 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) - (1 : Rat))) = N3.frac (-564006851966988078889421694523879) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1695043252829 : Int) * (2148439309109097955913105408 : Int) = (159931249235260521662578125 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.hi) = N3.frac (159931249235260521662578125) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-564006851966988078889421694523879 : Int) * 2148439309109097955913105408 + (159931249235260521662578125 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (-512828852211704711957396694523879 : Int) * 687500578914911345892193730560000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.hi)) = N3.frac (-512828852211704711957396694523879) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-820161181271 : Int) * 343750289457455672946096865280000 ≤ (-256414426497371156414404632650613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300956047557500477244129056653312 rfl
  have hInt80 : (-256414426497371156414404632650613 : Int) * 1099511627776 < ((-820161181271 : Int)+1) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42794241899955195701967808626687 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.lo))) = N3.frac (-820161181271) 1099511627776 := root129_rdn_cert (-820161181271 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-820161180017 : Int)-1) * 687500578914911345892193730560000 < (-512828852211704711957396694523879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122633858671716311439123358416895 rfl
  have hInt84 : (-512828852211704711957396694523879 : Int) * 1099511627776 ≤ (-820161180017 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 564866720243195034453070372143104 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.hi))) = N3.frac (-820161180017) 1099511627776 := root129_rup_cert (-820161180017 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P04.g.lo = N3.frac (-820161181271) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-820161181271 : Int) * 1099511627776 = (-820161181271 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.lo))) = q11EdgeS000G027082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P04.g.hi = N3.frac (-820161180017) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-820161180017 : Int) * 1099511627776 = (-820161180017 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P04AtanValue.hi))) = q11EdgeS000G027082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P04.l.lo = N3.frac (554577272449) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554577272449 : Int) * 1099511627776 = (554577272449 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.lo) = q11EdgeS000G027082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P04.l.hi = N3.frac (1109154546411) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109154546411 : Int) * 2199023255552 = (1109154546411 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P04LogValue.hi) = q11EdgeS000G027082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P04.a.lo = N3.frac (1695043252827) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695043252827 : Int) * 1099511627776 = (1695043252827 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G027082P04AtanValue.lo = q11EdgeS000G027082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P04.a.hi = N3.frac (1695043252829) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695043252829 : Int) * 1099511627776 = (1695043252829 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082P04AtanValue.hi = q11EdgeS000G027082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P04_exact : edge (q11EdgeS000G027082X - pinnedEdge 4) q11EdgeS000G027082Y = q11EdgeS000G027082P04 := by
  rw [q11EdgeS000G027082P04U_exact]
  exact q11EdgeS000G027082P04AtU_exact

end Li2Lean.P0.Q11Data
end
