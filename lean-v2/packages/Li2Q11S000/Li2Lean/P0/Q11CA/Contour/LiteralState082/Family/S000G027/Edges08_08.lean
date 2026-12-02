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
def q11EdgeS000G027082P08U : Rat := ((361180278394348139719 : Rat) / 312639066994466405000)
def q11EdgeS000G027082P08LogArgument : Rat := ((130679093884044223889399229063835945398961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082P08AtanArgument : Rat := ((361180278394348139719 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082P08U_exact : q11EdgeS000G027082X - pinnedEdge 8 = q11EdgeS000G027082P08U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (40 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (361180278394348139719 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 8) = N3.frac (361180278394348139719) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P08U = N3.frac (361180278394348139719) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (361180278394348139719 : Int) * 312639066994466405000 = (361180278394348139719 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 8) = q11EdgeS000G027082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P08LogArgument_exact : q11EdgeS000G027082P08U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P08LogArgument := by
  have hBridge1 : q11EdgeS000G027082P08U = N3.frac (361180278394348139719) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361180278394348139719 : Int) * (361180278394348139719 : Int) * (97743186211170453044118890673624025000000 : Int) = (130451193501018825620492979063835945398961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082P08U * q11EdgeS000G027082P08U) = N3.frac (130451193501018825620492979063835945398961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08U ^ 2) = (q11EdgeS000G027082P08U * q11EdgeS000G027082P08U) := pow_two q11EdgeS000G027082P08U
  have hBridge8 : (q11EdgeS000G027082P08U ^ 2) = N3.frac (130451193501018825620492979063835945398961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((130451193501018825620492979063835945398961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (130679093884044223889399229063835945398961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P08U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P08LogArgument = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130679093884044223889399229063835945398961 : Int) * 97743186211170453044118890673624025000000 = (130679093884044223889399229063835945398961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P08U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P08AtanArgument_exact : q11EdgeS000G027082P08U / q11EdgeS000G027082Y = q11EdgeS000G027082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P08U = N3.frac (361180278394348139719) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361180278394348139719 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (361180278394348139719 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P08U / q11EdgeS000G027082Y) = N3.frac (361180278394348139719) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P08AtanArgument = N3.frac (361180278394348139719) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (361180278394348139719 : Int) * 15096369862500000000 = (361180278394348139719 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P08U / q11EdgeS000G027082Y) = q11EdgeS000G027082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P08LogK : Int := 1
def q11EdgeS000G027082P08LogDown : Rat := ((367501789133 : Rat) / 549755813888)
def q11EdgeS000G027082P08LogUp : Rat := ((735003578267 : Rat) / 1099511627776)
def q11EdgeS000G027082P08LogY : Rat := ((-182254024755 : Rat) / 917257603021)
theorem q11EdgeS000G027082P08LogK_exact : logRed q11EdgeS000G027082P08LogArgument = q11EdgeS000G027082P08LogK := by
  have hBridge1 : q11EdgeS000G027082P08LogArgument = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14288184867005394702193141675599949493359 : Int) * 130679093884044223889399229063835945398961 + (19102784798052666168673479294701051857883 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P08LogArgument.num = (130679093884044223889399229063835945398961 : Int) ∧ q11EdgeS000G027082P08LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-14288184867005394702193141675599949493359) (19102784798052666168673479294701051857883) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130679093884044223889399229063835945398961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130679093884044223889399229063835945398961 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130679093884044223889399229063835945398961 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130679093884044223889399229063835945398961 : Int) * 1 * (97743186211170453044118890673624025000000 : Int) = (130679093884044223889399229063835945398961 : Int) * 97743186211170453044118890673624025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P08LogArgument / pow2z (0 : Int)) = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt41 : (4 : Int) * 97743186211170453044118890673624025000000 < (130679093884044223889399229063835945398961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1064536807450859491722124497011736196882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130679093884044223889399229063835945398961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G027082P08LogDown_exact : rdn (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK) = q11EdgeS000G027082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogArgument = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195486372422340906088237781347248050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130679093884044223889399229063835945398961 : Int) * 1 * (195486372422340906088237781347248050000000 : Int) = (130679093884044223889399229063835945398961 : Int) * 97743186211170453044118890673624025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK) = N3.frac (130679093884044223889399229063835945398961) (195486372422340906088237781347248050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195486372422340906088237781347248050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735003578266 : Int) * 195486372422340906088237781347248050000000 ≤ (130679093884044223889399229063835945398961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77722627644498114217521898340585549140736 rfl
  have hInt18 : (130679093884044223889399229063835945398961 : Int) * 1099511627776 < ((735003578266 : Int)+1) * 195486372422340906088237781347248050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117763744777842791870715883006662500859263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK)) = N3.frac (735003578266) 1099511627776 := root129_rdn_cert (735003578266 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P08LogDown = N3.frac (367501789133) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735003578266 : Int) * 549755813888 = (367501789133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK)) = q11EdgeS000G027082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P08LogUp_exact : rup (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK) = q11EdgeS000G027082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogArgument = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195486372422340906088237781347248050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130679093884044223889399229063835945398961 : Int) * 1 * (195486372422340906088237781347248050000000 : Int) = (130679093884044223889399229063835945398961 : Int) * 97743186211170453044118890673624025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK) = N3.frac (130679093884044223889399229063835945398961) (195486372422340906088237781347248050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195486372422340906088237781347248050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735003578267 : Int)-1) * 195486372422340906088237781347248050000000 < (130679093884044223889399229063835945398961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77722627644498114217521898340585549140735 rfl
  have hInt18 : (130679093884044223889399229063835945398961 : Int) * 1099511627776 ≤ (735003578267 : Int) * 195486372422340906088237781347248050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117763744777842791870715883006662500859264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK)) = N3.frac (735003578267) 1099511627776 := root129_rup_cert (735003578267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P08LogUp = N3.frac (735003578267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735003578267 : Int) * 1099511627776 = (735003578267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P08LogArgument / pow2z q11EdgeS000G027082P08LogK)) = q11EdgeS000G027082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P08LogY_exact : logCoordinate q11EdgeS000G027082P08LogDown = q11EdgeS000G027082P08LogY := by
  have hBridge1 : q11EdgeS000G027082P08LogDown = N3.frac (367501789133) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367501789133 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182254024755 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P08LogDown - (1 : Rat)) = N3.frac (-182254024755) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367501789133 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917257603021 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P08LogDown + (1 : Rat)) = N3.frac (917257603021) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182254024755 : Int) * 549755813888 * (917257603021 : Int) = (-182254024755 : Int) * 549755813888 * (917257603021 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P08LogDown - (1 : Rat)) / (q11EdgeS000G027082P08LogDown + (1 : Rat))) = N3.frac (-182254024755) (917257603021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P08LogDown = ((q11EdgeS000G027082P08LogDown - (1 : Rat)) / (q11EdgeS000G027082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P08LogDown = N3.frac (-182254024755) (917257603021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt23 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182254024755 : Int) * 917257603021 = (-182254024755 : Int) * 917257603021 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P08LogDown = q11EdgeS000G027082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P08LogH0 : Rat := ((2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132 : Rat) / 2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407)
def q11EdgeS000G027082P08LogH1 : Rat := ((3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607 : Rat) / 10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581)
def q11EdgeS000G027082P08LogH2 : Rat := ((4290429832718692326058967161998086488526887188053948343709672966572861472 : Rat) / 20845675160676590142527241759065288930575487546948606161430339136406444235)
def q11EdgeS000G027082P08LogH3 : Rat := ((730327955781856974651386847598899858925996788181 : Rat) / 4955224337098081647518824417855659515200418085367)
def q11EdgeS000G027082P08LogH4 : Rat := ((868538670832063644261916 : Rat) / 7572253592698473854937969)
def q11EdgeS000G027082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P08LogP1 : Rat := ((33216529539396152810025 : Rat) / 841361510299830428326441)
def q11EdgeS000G027082P08LogP2 : Rat := ((1103337834641577195553463472705840703740500625 : Rat) / 707889191014011663931260631122237073600059726481)
def q11EdgeS000G027082P08LogP3 : Rat := ((36649053776305336777250558489607541483458500485977284725994018765625 : Rat) / 595590718876474004072206907401865398016442501341388747469438261040184121)
def q11EdgeS000G027082P08LogP4 : Rat := ((1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625 : Rat) / 501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361)
def q11EdgeS000G027082P08LogP5 : Rat := ((40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625 : Rat) / 421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201)
def q11EdgeS000G027082P08LogP6 : Rat := ((1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625 : Rat) / 354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641)
theorem q11EdgeS000G027082P08LogH6_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 6 0 = q11EdgeS000G027082P08LogH6 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P08LogH5_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 5 1 = q11EdgeS000G027082P08LogH5 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33216529539396152810025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841361510299830428326441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH6)) = q11EdgeS000G027082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 5 0 q11EdgeS000G027082P08LogH6 q11EdgeS000G027082P08LogH5 q11EdgeS000G027082P08LogH6_exact hBridge32
theorem q11EdgeS000G027082P08LogH4_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 4 2 = q11EdgeS000G027082P08LogH4 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH4 = N3.frac (868538670832063644261916) (7572253592698473854937969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33216529539396152810025 : Int) * (1 : Int) * (841361510299830428326441 : Int) = (3019684503581468437275 : Int) * 841361510299830428326441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH5) = N3.frac (3019684503581468437275) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7572253592698473854937969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841361510299830428326441 + (3019684503581468437275 : Int) * 9) * (7572253592698473854937969 : Int) = (868538670832063644261916 : Int) * 9 * 841361510299830428326441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH5)) = N3.frac (868538670832063644261916) (7572253592698473854937969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7572253592698473854937969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7572253592698473854937969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (868538670832063644261916 : Int) * 7572253592698473854937969 = (868538670832063644261916 : Int) * 7572253592698473854937969 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH5)) = q11EdgeS000G027082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 4 1 q11EdgeS000G027082P08LogH5 q11EdgeS000G027082P08LogH4 q11EdgeS000G027082P08LogH5_exact hBridge32
theorem q11EdgeS000G027082P08LogH3_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 3 3 = q11EdgeS000G027082P08LogH3 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH3 = N3.frac (730327955781856974651386847598899858925996788181) (4955224337098081647518824417855659515200418085367) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P08LogH4 = N3.frac (868538670832063644261916) (7572253592698473854937969) := rfl
  have hInt19 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7572253592698473854937969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707889191014011663931260631122237073600059726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33216529539396152810025 : Int) * (868538670832063644261916 : Int) * (707889191014011663931260631122237073600059726481 : Int) = (3205537823977901531446602353808969332276723100 : Int) * 841361510299830428326441 * 7572253592698473854937969 := rfl
  have hBridge23 : ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH4) = N3.frac (3205537823977901531446602353808969332276723100) (707889191014011663931260631122237073600059726481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707889191014011663931260631122237073600059726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4955224337098081647518824417855659515200418085367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 707889191014011663931260631122237073600059726481 + (3205537823977901531446602353808969332276723100 : Int) * 7) * (4955224337098081647518824417855659515200418085367 : Int) = (730327955781856974651386847598899858925996788181 : Int) * 7 * 707889191014011663931260631122237073600059726481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH4)) = N3.frac (730327955781856974651386847598899858925996788181) (4955224337098081647518824417855659515200418085367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4955224337098081647518824417855659515200418085367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4955224337098081647518824417855659515200418085367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (730327955781856974651386847598899858925996788181 : Int) * 4955224337098081647518824417855659515200418085367 = (730327955781856974651386847598899858925996788181 : Int) * 4955224337098081647518824417855659515200418085367 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH4)) = q11EdgeS000G027082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 3 2 q11EdgeS000G027082P08LogH4 q11EdgeS000G027082P08LogH3 q11EdgeS000G027082P08LogH4_exact hBridge32
theorem q11EdgeS000G027082P08LogH2_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 2 4 = q11EdgeS000G027082P08LogH2 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH2 = N3.frac (4290429832718692326058967161998086488526887188053948343709672966572861472) (20845675160676590142527241759065288930575487546948606161430339136406444235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P08LogH3 = N3.frac (730327955781856974651386847598899858925996788181) (4955224337098081647518824417855659515200418085367) := rfl
  have hInt19 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4955224337098081647518824417855659515200418085367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4169135032135318028505448351813057786115097509389721232286067827281288847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33216529539396152810025 : Int) * (730327955781856974651386847598899858925996788181 : Int) * (4169135032135318028505448351813057786115097509389721232286067827281288847 : Int) = (24258960116674859510703762037005740482357935732845422284721027858314525 : Int) * 841361510299830428326441 * 4955224337098081647518824417855659515200418085367 := rfl
  have hBridge23 : ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH3) = N3.frac (24258960116674859510703762037005740482357935732845422284721027858314525) (4169135032135318028505448351813057786115097509389721232286067827281288847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4169135032135318028505448351813057786115097509389721232286067827281288847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20845675160676590142527241759065288930575487546948606161430339136406444235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4169135032135318028505448351813057786115097509389721232286067827281288847 + (24258960116674859510703762037005740482357935732845422284721027858314525 : Int) * 5) * (20845675160676590142527241759065288930575487546948606161430339136406444235 : Int) = (4290429832718692326058967161998086488526887188053948343709672966572861472 : Int) * 5 * 4169135032135318028505448351813057786115097509389721232286067827281288847 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH3)) = N3.frac (4290429832718692326058967161998086488526887188053948343709672966572861472) (20845675160676590142527241759065288930575487546948606161430339136406444235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20845675160676590142527241759065288930575487546948606161430339136406444235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20845675160676590142527241759065288930575487546948606161430339136406444235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4290429832718692326058967161998086488526887188053948343709672966572861472 : Int) * 20845675160676590142527241759065288930575487546948606161430339136406444235 = (4290429832718692326058967161998086488526887188053948343709672966572861472 : Int) * 20845675160676590142527241759065288930575487546948606161430339136406444235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH3)) = q11EdgeS000G027082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 2 3 q11EdgeS000G027082P08LogH3 q11EdgeS000G027082P08LogH2 q11EdgeS000G027082P08LogH3_exact hBridge32
theorem q11EdgeS000G027082P08LogH1_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 1 5 = q11EdgeS000G027082P08LogH1 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH1 = N3.frac (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607) (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P08LogH2 = N3.frac (4290429832718692326058967161998086488526887188053948343709672966572861472) (20845675160676590142527241759065288930575487546948606161430339136406444235) := rfl
  have hInt19 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20845675160676590142527241759065288930575487546948606161430339136406444235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3507749747281303243229469835936635668842406231711203574734519461063513502937554148993167728503527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33216529539396152810025 : Int) * (4290429832718692326058967161998086488526887188053948343709672966572861472 : Int) * (3507749747281303243229469835936635668842406231711203574734519461063513502937554148993167728503527 : Int) = (28502637855041387632087380568530420296540974846763506873345243836370798831784927674807571571360 : Int) * 841361510299830428326441 * 20845675160676590142527241759065288930575487546948606161430339136406444235 := rfl
  have hBridge23 : ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH2) = N3.frac (28502637855041387632087380568530420296540974846763506873345243836370798831784927674807571571360) (3507749747281303243229469835936635668842406231711203574734519461063513502937554148993167728503527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3507749747281303243229469835936635668842406231711203574734519461063513502937554148993167728503527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3507749747281303243229469835936635668842406231711203574734519461063513502937554148993167728503527 + (28502637855041387632087380568530420296540974846763506873345243836370798831784927674807571571360 : Int) * 3) * (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 : Int) = (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607 : Int) * 3 * 3507749747281303243229469835936635668842406231711203574734519461063513502937554148993167728503527 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH2)) = N3.frac (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607) (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607 : Int) * 10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 = (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607 : Int) * 10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH2)) = q11EdgeS000G027082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 1 4 q11EdgeS000G027082P08LogH2 q11EdgeS000G027082P08LogH1 q11EdgeS000G027082P08LogH2_exact hBridge32
theorem q11EdgeS000G027082P08LogH0_exact : hsum (q11EdgeS000G027082P08LogY ^ 2) 0 6 = q11EdgeS000G027082P08LogH0 := by
  have hBridge1 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt2 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge6 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge8 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P08LogH0 = N3.frac (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132) (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P08LogH1 = N3.frac (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607) (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581) := rfl
  have hInt19 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33216529539396152810025 : Int) * (3593257660846427406125731977642226929732029156251494095354555192572625899432908932017590443217607 : Int) * (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) = (39785183078055626265894232140089599668862730831783023900574308137924621309843754549337558584040145089067804405202036725 : Int) * 841361510299830428326441 * 10523249241843909729688409507809907006527218695133610724203558383190540508812662446979503185510581 := rfl
  have hBridge23 : ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH1) = N3.frac (39785183078055626265894232140089599668862730831783023900574308137924621309843754549337558584040145089067804405202036725) (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 + (39785183078055626265894232140089599668862730831783023900574308137924621309843754549337558584040145089067804405202036725 : Int) * 1) * (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) = (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132 : Int) * 1 * 2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH1)) = N3.frac (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132) (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132 : Int) * 2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 = (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132 : Int) * 2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P08LogY ^ 2) * q11EdgeS000G027082P08LogH1)) = q11EdgeS000G027082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 0 5 q11EdgeS000G027082P08LogH1 q11EdgeS000G027082P08LogH0 q11EdgeS000G027082P08LogH1_exact hBridge32
theorem q11EdgeS000G027082P08LogP0_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P08LogP0 := by
  have hBridge1 : q11EdgeS000G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P08LogP1_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P08LogP1 := by
  have hBridge1 : q11EdgeS000G027082P08LogP1 = N3.frac (33216529539396152810025) (841361510299830428326441) := rfl
  have hBridge2 : q11EdgeS000G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt4 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge8 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge10 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33216529539396152810025 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 1 * 841361510299830428326441 := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogP0 * (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33216529539396152810025 : Int) * 841361510299830428326441 = (33216529539396152810025 : Int) * 841361510299830428326441 := rfl
  have hBridge19 : (q11EdgeS000G027082P08LogP0 * (q11EdgeS000G027082P08LogY ^ 2)) = q11EdgeS000G027082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 0 q11EdgeS000G027082P08LogP0 q11EdgeS000G027082P08LogP1 q11EdgeS000G027082P08LogP0_exact hBridge19
theorem q11EdgeS000G027082P08LogP2_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P08LogP2 := by
  have hBridge1 : q11EdgeS000G027082P08LogP2 = N3.frac (1103337834641577195553463472705840703740500625) (707889191014011663931260631122237073600059726481) := rfl
  have hBridge2 : q11EdgeS000G027082P08LogP1 = N3.frac (33216529539396152810025) (841361510299830428326441) := rfl
  have hBridge3 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt4 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge8 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge10 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge9.trans hBridge8
  have hInt11 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707889191014011663931260631122237073600059726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33216529539396152810025 : Int) * (33216529539396152810025 : Int) * (707889191014011663931260631122237073600059726481 : Int) = (1103337834641577195553463472705840703740500625 : Int) * 841361510299830428326441 * 841361510299830428326441 := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogP1 * (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (1103337834641577195553463472705840703740500625) (707889191014011663931260631122237073600059726481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707889191014011663931260631122237073600059726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707889191014011663931260631122237073600059726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1103337834641577195553463472705840703740500625 : Int) * 707889191014011663931260631122237073600059726481 = (1103337834641577195553463472705840703740500625 : Int) * 707889191014011663931260631122237073600059726481 := rfl
  have hBridge19 : (q11EdgeS000G027082P08LogP1 * (q11EdgeS000G027082P08LogY ^ 2)) = q11EdgeS000G027082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 1 q11EdgeS000G027082P08LogP1 q11EdgeS000G027082P08LogP2 q11EdgeS000G027082P08LogP1_exact hBridge19
theorem q11EdgeS000G027082P08LogP3_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P08LogP3 := by
  have hBridge1 : q11EdgeS000G027082P08LogP3 = N3.frac (36649053776305336777250558489607541483458500485977284725994018765625) (595590718876474004072206907401865398016442501341388747469438261040184121) := rfl
  have hBridge2 : q11EdgeS000G027082P08LogP2 = N3.frac (1103337834641577195553463472705840703740500625) (707889191014011663931260631122237073600059726481) := rfl
  have hBridge3 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt4 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge8 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge10 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge9.trans hBridge8
  have hInt11 : (707889191014011663931260631122237073600059726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595590718876474004072206907401865398016442501341388747469438261040184121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1103337834641577195553463472705840703740500625 : Int) * (33216529539396152810025 : Int) * (595590718876474004072206907401865398016442501341388747469438261040184121 : Int) = (36649053776305336777250558489607541483458500485977284725994018765625 : Int) * 707889191014011663931260631122237073600059726481 * 841361510299830428326441 := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogP2 * (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (36649053776305336777250558489607541483458500485977284725994018765625) (595590718876474004072206907401865398016442501341388747469438261040184121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595590718876474004072206907401865398016442501341388747469438261040184121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595590718876474004072206907401865398016442501341388747469438261040184121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36649053776305336777250558489607541483458500485977284725994018765625 : Int) * 595590718876474004072206907401865398016442501341388747469438261040184121 = (36649053776305336777250558489607541483458500485977284725994018765625 : Int) * 595590718876474004072206907401865398016442501341388747469438261040184121 := rfl
  have hBridge19 : (q11EdgeS000G027082P08LogP2 * (q11EdgeS000G027082P08LogY ^ 2)) = q11EdgeS000G027082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 2 q11EdgeS000G027082P08LogP2 q11EdgeS000G027082P08LogP3 q11EdgeS000G027082P08LogP2_exact hBridge19
theorem q11EdgeS000G027082P08LogP4_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P08LogP4 := by
  have hBridge1 : q11EdgeS000G027082P08LogP4 = N3.frac (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625) (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361) := rfl
  have hBridge2 : q11EdgeS000G027082P08LogP3 = N3.frac (36649053776305336777250558489607541483458500485977284725994018765625) (595590718876474004072206907401865398016442501341388747469438261040184121) := rfl
  have hBridge3 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt4 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge8 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge10 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge9.trans hBridge8
  have hInt11 : (595590718876474004072206907401865398016442501341388747469438261040184121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36649053776305336777250558489607541483458500485977284725994018765625 : Int) * (33216529539396152810025 : Int) * (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 : Int) = (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625 : Int) * 595590718876474004072206907401865398016442501341388747469438261040184121 * 841361510299830428326441 := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogP3 * (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625) (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625 : Int) * 501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 = (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625 : Int) * 501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 := rfl
  have hBridge19 : (q11EdgeS000G027082P08LogP3 * (q11EdgeS000G027082P08LogY ^ 2)) = q11EdgeS000G027082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 3 q11EdgeS000G027082P08LogP3 q11EdgeS000G027082P08LogP4 q11EdgeS000G027082P08LogP3_exact hBridge19
theorem q11EdgeS000G027082P08LogP5_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P08LogP5 := by
  have hBridge1 : q11EdgeS000G027082P08LogP5 = N3.frac (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625) (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201) := rfl
  have hBridge2 : q11EdgeS000G027082P08LogP4 = N3.frac (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625) (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361) := rfl
  have hBridge3 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt4 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge8 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge10 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge9.trans hBridge8
  have hInt11 : (501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1217354377351564342983126936201007912441625808591214175406986574918225172992219925625390625 : Int) * (33216529539396152810025 : Int) * (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 : Int) = (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625 : Int) * 501107106754471891889924262276662238406058033101600510676359923009073357562507735570452532643361 * 841361510299830428326441 := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogP4 * (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625) (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625 : Int) * 421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 = (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625 : Int) * 421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 := rfl
  have hBridge19 : (q11EdgeS000G027082P08LogP4 * (q11EdgeS000G027082P08LogY ^ 2)) = q11EdgeS000G027082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 4 q11EdgeS000G027082P08LogP4 q11EdgeS000G027082P08LogP5 q11EdgeS000G027082P08LogP4_exact hBridge19
theorem q11EdgeS000G027082P08LogP6_exact : (q11EdgeS000G027082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P08LogP6 := by
  have hBridge1 : q11EdgeS000G027082P08LogP6 = N3.frac (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625) (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641) := rfl
  have hBridge2 : q11EdgeS000G027082P08LogP5 = N3.frac (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625) (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201) := rfl
  have hBridge3 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hInt4 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge8 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge10 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge9.trans hBridge8
  have hInt11 : (421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40436287635211447943942219686709706392127287467005834856134669194861753947820763263586730404725466876582041015625 : Int) * (33216529539396152810025 : Int) * (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 : Int) = (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625 : Int) * 421612232160920828668680334390090857971735639332574904704636345111228841323120550094605301273604697158606995197139408201 * 841361510299830428326441 := rfl
  have hBridge15 : (q11EdgeS000G027082P08LogP5 * (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625) (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625 : Int) * 354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 = (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625 : Int) * 354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 := rfl
  have hBridge19 : (q11EdgeS000G027082P08LogP5 * (q11EdgeS000G027082P08LogY ^ 2)) = q11EdgeS000G027082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08LogY ^ 2) 5 q11EdgeS000G027082P08LogP5 q11EdgeS000G027082P08LogP6 q11EdgeS000G027082P08LogP5_exact hBridge19
def q11EdgeS000G027082P08LogPositive : QI := ⟨((79824863379 : Rat) / 274877906944), ((319299456963 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P08LogPositive_exact : logPos q11EdgeS000G027082P08LogArgument q11EdgeS000G027082P08LogK = q11EdgeS000G027082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P08LogArgument q11EdgeS000G027082P08LogK q11EdgeS000G027082P08LogDown q11EdgeS000G027082P08LogUp q11EdgeS000G027082P08LogY q11EdgeS000G027082P08LogH0 q11EdgeS000G027082P08LogP6 q11EdgeS000G027082P08LogPositive
    q11EdgeS000G027082P08LogDown_exact q11EdgeS000G027082P08LogUp_exact q11EdgeS000G027082P08LogY_exact q11EdgeS000G027082P08LogH0_exact q11EdgeS000G027082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08LogDown = N3.frac (367501789133) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082P08LogUp = N3.frac (735003578267) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P08LogY = N3.frac (-182254024755) (917257603021) := rfl
  have hBridge7 : q11EdgeS000G027082P08LogH0 = N3.frac (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132) (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407) := rfl
  have hBridge8 : q11EdgeS000G027082P08LogP6 = N3.frac (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625) (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367501789133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367501789132 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917257603021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917257603020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182254024755 : Int) * 1 < (0 : Int) * 917257603021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182254024754 rfl
  have hBridge16 : q11EdgeS000G027082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082P08LogY) = N3.frac (182254024755) (917257603021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182254024755) (917257603021))
  have hInt18 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182254024755 : Int) * (2991070808204501426946656572870725605471012206159807356833028723916526510571687605211574667499273025199316770785177894132 : Int) * (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) = (-545134693122461060169168771096464685914326222056356693498277935450308683211346122002356996462943399879180017551768472704212297237660 : Int) * 917257603021 * 2951285625126445800680762340730636005802149475328024332932454415778601889261843850662237108915232880110248966379975857407 := rfl
  have hBridge22 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0) = N3.frac (-545134693122461060169168771096464685914326222056356693498277935450308683211346122002356996462943399879180017551768472704212297237660) (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-545134693122461060169168771096464685914326222056356693498277935450308683211346122002356996462943399879180017551768472704212297237660 : Int) * (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) = (-1090269386244922120338337542192929371828652444112713386996555870900617366422692244004713992925886799758360035103536945408424594475320 : Int) * 1 * 2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) = N3.frac (-1090269386244922120338337542192929371828652444112713386996555870900617366422692244004713992925886799758360035103536945408424594475320) (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325377234228466781331079775604845848281276584146782211728608934178079115873692243305403920813356682195295447312430793803760412326357425300633086760140918461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182254024755 : Int) * (1343153142698520466114585733570862007097239086529427730851688380624447637840506535740284006168903068701687531994255408462664648681640625 : Int) * (325377234228466781331079775604845848281276584146782211728608934178079115873692243305403920813356682195295447312430793803760412326357425300633086760140918461 : Int) = (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * 917257603021 * 354728304411795087555607951462440024387091772772858972421489861182680029296912748173937734154386714609825181580560270363404822765721925580542641 := rfl
  have hBridge32 : ((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) = N3.frac (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875) (325377234228466781331079775604845848281276584146782211728608934178079115873692243305403920813356682195295447312430793803760412326357425300633086760140918461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917257603021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182254024755 : Int) * (-182254024755 : Int) * (841361510299830428326441 : Int) = (33216529539396152810025 : Int) * 917257603021 * 917257603021 := rfl
  have hBridge37 : (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) = N3.frac (33216529539396152810025) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082P08LogY ^ 2) = (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogY) := pow_two q11EdgeS000G027082P08LogY
  have hBridge39 : (q11EdgeS000G027082P08LogY ^ 2) = N3.frac (33216529539396152810025) (841361510299830428326441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841361510299830428326441 - (33216529539396152810025 : Int) * 1) * (841361510299830428326441 : Int) = (808144980760434275516416 : Int) * 1 * 841361510299830428326441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2)) = N3.frac (808144980760434275516416) (841361510299830428326441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325377234228466781331079775604845848281276584146782211728608934178079115873692243305403920813356682195295447312430793803760412326357425300633086760140918461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841361510299830428326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312531504563051795572253239770059527011657976343478420345184716781551960251735754276846251722951164932744561860401065246296077978044318382884532599375527936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808144980760434275516416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * 841361510299830428326441 * (312531504563051795572253239770059527011657976343478420345184716781551960251735754276846251722951164932744561860401065246296077978044318382884532599375527936 : Int) = (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * 325377234228466781331079775604845848281276584146782211728608934178079115873692243305403920813356682195295447312430793803760412326357425300633086760140918461 * (808144980760434275516416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))) = N3.frac (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875) (312531504563051795572253239770059527011657976343478420345184716781551960251735754276846251722951164932744561860401065246296077978044318382884532599375527936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312531504563051795572253239770059527011657976343478420345184716781551960251735754276846251722951164932744561860401065246296077978044318382884532599375527936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * (156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 : Int) = (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * 1 * 312531504563051795572253239770059527011657976343478420345184716781551960251735754276846251722951164932744561860401065246296077978044318382884532599375527936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2)))) = N3.frac (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875) (156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G027082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G027082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G027082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735003578267 : Int) * 549755813888 - (367501789133 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G027082P08LogUp - q11EdgeS000G027082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735003578266 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367501789133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735003578266 : Int) = (1 : Int) * 1099511627776 * (367501789133 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082P08LogUp - q11EdgeS000G027082P08LogDown) / q11EdgeS000G027082P08LogDown) = N3.frac (1) (735003578266) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1090269386244922120338337542192929371828652444112713386996555870900617366422692244004713992925886799758360035103536945408424594475320 : Int) * 156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 - (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * 2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547) * (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) = (-440547867798861999278559509055232042988198016545449606143494614692536335101036222912498294213442969050201885199810080536140312441811666861432742566129129685 : Int) * 2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 * 156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) = N3.frac (-440547867798861999278559509055232042988198016545449606143494614692536335101036222912498294213442969050201885199810080536140312441811666861432742566129129685) (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-440547867798861999278559509055232042988198016545449606143494614692536335101036222912498294213442969050201885199810080536140312441811666861432742566129129685 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776) * (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 : Int) = (151471276991494951649336293468336958300099979256005931232839177651470937726861482838280982322584185398849397768500203857566571201930750267084034026138840690215257739474471 : Int) * 1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogK : Rat) * L2.lo)) = N3.frac (151471276991494951649336293468336958300099979256005931232839177651470937726861482838280982322584185398849397768500203857566571201930750267084034026138840690215257739474471) (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1090269386244922120338337542192929371828652444112713386996555870900617366422692244004713992925886799758360035103536945408424594475320 : Int) * 156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 + (244795066119132196533121846952793718788189198168487908694627091355873942145184952906549013511037832594352825166355879731747119374087108582763671875 : Int) * 2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547) * (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) = (-440547864371731073610708757591526185649085953510800831784663892967757056118801032879908953521756779895672228878870528207157996197351995624213222407437723435 : Int) * 2707089178333817245169507194685548460502917076108936377333185609315427290366940969493232294005143421083933233117239470456994108426547 * 156265752281525897786126619885029763505828988171739210172592358390775980125867877138423125861475582466372280930200532623148038989022159191442266299687763968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) = N3.frac (-440547864371731073610708757591526185649085953510800831784663892967757056118801032879908953521756779895672228878870528207157996197351995624213222407437723435) (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735003578266 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-440547864371731073610708757591526185649085953510800831784663892967757056118801032879908953521756779895672228878870528207157996197351995624213222407437723435 : Int) * 735003578266 + (1 : Int) * 1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776) * (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) = (-440547864370242835596206452716154173184751728148665385185689451409486240389200060955378789386904176196973585954154361793425376976947112696833165142387238699 : Int) * 1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 * 735003578266 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogUp - q11EdgeS000G027082P08LogDown) / q11EdgeS000G027082P08LogDown)) = N3.frac (-440547864370242835596206452716154173184751728148665385185689451409486240389200060955378789386904176196973585954154361793425376976947112696833165142387238699) (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-440547864370242835596206452716154173184751728148665385185689451409486240389200060955378789386904176196973585954154361793425376976947112696833165142387238699 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776) * (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 : Int) = (151471278626387970220926200449351472788295958725295438766077572484202313031581554853020465530010193620092903783651250524655814819644658411539759551358303132775499373890009 : Int) * 1093860265970681284502886339195208344540802917202174471208146508735431860881075139968961881030329077264605966511403728362036272923155114340095864097814347776 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogUp - q11EdgeS000G027082P08LogDown) / q11EdgeS000G027082P08LogDown)) + ((q11EdgeS000G027082P08LogK : Rat) * L2.hi)) = N3.frac (151471278626387970220926200449351472788295958725295438766077572484202313031581554853020465530010193620092903783651250524655814819644658411539759551358303132775499373890009) (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319299453516 : Int) * 521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 ≤ (151471276991494951649336293468336958300099979256005931232839177651470937726861482838280982322584185398849397768500203857566571201930750267084034026138840690215257739474471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97626254193215637321898090004615415955047614318580466772185788797652507495817983463423405942291585337167784677699989256352251728758981754630184719513392960957740006506496 rfl
  have hInt115 : (151471276991494951649336293468336958300099979256005931232839177651470937726861482838280982322584185398849397768500203857566571201930750267084034026138840690215257739474471 : Int) * 1099511627776 < ((319299453516 : Int)+1) * 521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423966966503558504229542310688900525922700358743064312055551308339527754536249859005296973424740025754734932202814026114034002068369273297982055164774607039042259993493503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogK : Rat) * L2.lo))) = N3.frac (319299453516) 1099511627776 := root129_rdn_cert (319299453516 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319299456963 : Int)-1) * 521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 < (151471278626387970220926200449351472788295958725295438766077572484202313031581554853020465530010193620092903783651250524655814819644658411539759551358303132775499373890009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271271822376540864085972052947376629212715473959034553588010759514403941936185882226983857568765404228380053867836840878559878609850592249975233318173573357072628773289983 rfl
  have hInt119 : (151471278626387970220926200449351472788295958725295438766077572484202313031581554853020465530010193620092903783651250524655814819644658411539759551358303132775499373890009 : Int) * 1099511627776 ≤ (319299456963 : Int) * 521593220696774141551440400693515941877747973061644778827737097137180262032067842468720379367031611091902716880514015370386253797128255052612239884288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250321398320233277465468347746139312665032499102610225239726337622776320095881960241736521798266206863522663012677174491826375187277662802637006566114426642927371226710016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogUp - q11EdgeS000G027082P08LogDown) / q11EdgeS000G027082P08LogDown)) + ((q11EdgeS000G027082P08LogK : Rat) * L2.hi))) = N3.frac (319299456963) 1099511627776 := root129_rup_cert (319299456963 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082P08LogPositive.lo = N3.frac (79824863379) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G027082P08LogPositive.hi = N3.frac (319299456963) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319299453516 : Int) * 274877906944 = (79824863379 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogK : Rat) * L2.lo))) = q11EdgeS000G027082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319299456963 : Int) * 1099511627776 = (319299456963 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082P08LogY * q11EdgeS000G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P08LogY) * q11EdgeS000G027082P08LogP6) / ((1 : Rat) - (q11EdgeS000G027082P08LogY ^ 2))))) + ((q11EdgeS000G027082P08LogUp - q11EdgeS000G027082P08LogDown) / q11EdgeS000G027082P08LogDown)) + ((q11EdgeS000G027082P08LogK : Rat) * L2.hi))) = q11EdgeS000G027082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082P08LogValue : QI := ⟨((79824863379 : Rat) / 274877906944), ((319299456963 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P08LogValue_exact : logI q11EdgeS000G027082P08LogArgument = q11EdgeS000G027082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P08LogArgument q11EdgeS000G027082P08LogK q11EdgeS000G027082P08LogPositive q11EdgeS000G027082P08LogValue q11EdgeS000G027082P08LogK_exact q11EdgeS000G027082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08LogArgument = N3.frac (130679093884044223889399229063835945398961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (130679093884044223889399229063835945398961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130679093884044223889399229063835945398960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P08LogPositive.lo = N3.frac (79824863379) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G027082P08LogPositive.hi = N3.frac (319299456963) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082P08LogValue.lo = N3.frac (79824863379) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G027082P08LogValue.hi = N3.frac (319299456963) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79824863379 : Int) * 274877906944 = (79824863379 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G027082P08LogPositive.lo = q11EdgeS000G027082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319299456963 : Int) * 1099511627776 = (319299456963 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082P08LogPositive.hi = q11EdgeS000G027082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P08AtanMagnitude : Rat := ((361180278394348139719 : Rat) / 15096369862500000000)
def q11EdgeS000G027082P08AtanReduced : Rat := ((15096369862500000000 : Rat) / 361180278394348139719)
def q11EdgeS000G027082P08AtanRatio : Rat := ((15096369862500000000 : Rat) / 361180278394348139719)
def q11EdgeS000G027082P08AtanDown : Rat := ((11489161503 : Rat) / 274877906944)
def q11EdgeS000G027082P08AtanUp : Rat := ((45956646013 : Rat) / 1099511627776)
def q11EdgeS000G027082P08AtanIndex : Nat := 0
theorem q11EdgeS000G027082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P08AtanArgument = q11EdgeS000G027082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P08AtanArgument = N3.frac (361180278394348139719) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (361180278394348139719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361180278394348139719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P08AtanMagnitude = N3.frac (361180278394348139719) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361180278394348139719 : Int) * 15096369862500000000 = (361180278394348139719 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082P08AtanArgument = q11EdgeS000G027082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P08AtanMagnitude = q11EdgeS000G027082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P08AtanMagnitude = N3.frac (361180278394348139719) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (361180278394348139719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346083908531848139718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (361180278394348139719 : Int) = (15096369862500000000 : Int) * 1 * (361180278394348139719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P08AtanMagnitude) = N3.frac (15096369862500000000) (361180278394348139719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P08AtanReduced = N3.frac (15096369862500000000) (361180278394348139719) := rfl
  have hInt14 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 361180278394348139719 = (15096369862500000000 : Int) * 361180278394348139719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P08AtanMagnitude) = q11EdgeS000G027082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P08AtanIndex_exact : atIdx q11EdgeS000G027082P08AtanReduced = q11EdgeS000G027082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P08AtanReduced = N3.frac (15096369862500000000) (361180278394348139719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (361180278394348139719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361180278394348139718 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 361180278394348139719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240409319494348139718 rfl
  have hBridge13 : q11EdgeS000G027082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P08AtanIndex]
theorem q11EdgeS000G027082P08AtanRatio_exact : (q11EdgeS000G027082P08AtanReduced - (q11EdgeS000G027082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P08AtanReduced * ((q11EdgeS000G027082P08AtanIndex : Rat) / 4)) = q11EdgeS000G027082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P08AtanReduced = N3.frac (15096369862500000000) (361180278394348139719) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 361180278394348139719) * (361180278394348139719 : Int) = (15096369862500000000 : Int) * 361180278394348139719 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P08AtanReduced - ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (361180278394348139719) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 361180278394348139719 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P08AtanReduced * ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P08AtanReduced * ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (361180278394348139719 : Int) = (15096369862500000000 : Int) * 361180278394348139719 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P08AtanReduced - ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P08AtanReduced * ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (361180278394348139719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P08AtanRatio = N3.frac (15096369862500000000) (361180278394348139719) := rfl
  have hInt35 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (361180278394348139719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 361180278394348139719 = (15096369862500000000 : Int) * 361180278394348139719 := rfl
  have hBridge38 : ((q11EdgeS000G027082P08AtanReduced - ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P08AtanReduced * ((q11EdgeS000G027082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P08AtanDown_exact : rdn q11EdgeS000G027082P08AtanRatio = q11EdgeS000G027082P08AtanDown := by
  have hBridge1 : q11EdgeS000G027082P08AtanRatio = N3.frac (15096369862500000000) (361180278394348139719) := rfl
  have hInt2 : 0 < (361180278394348139719 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45956646012 : Int) * 361180278394348139719 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341255102243199849372 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((45956646012 : Int)+1) * 361180278394348139719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19925176151148290346 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P08AtanRatio) = N3.frac (45956646012) 1099511627776 := root129_rdn_cert (45956646012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45956646012 : Int) * 274877906944 = (11489161503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P08AtanRatio) = q11EdgeS000G027082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P08AtanUp_exact : rup q11EdgeS000G027082P08AtanRatio = q11EdgeS000G027082P08AtanUp := by
  have hBridge1 : q11EdgeS000G027082P08AtanRatio = N3.frac (15096369862500000000) (361180278394348139719) := rfl
  have hInt2 : 0 < (361180278394348139719 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45956646013 : Int)-1) * 361180278394348139719 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341255102243199849371 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (45956646013 : Int) * 361180278394348139719 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19925176151148290347 rfl
  have hBridge5 : (rup q11EdgeS000G027082P08AtanRatio) = N3.frac (45956646013) 1099511627776 := root129_rup_cert (45956646013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P08AtanUp = N3.frac (45956646013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45956646013 : Int) * 1099511627776 = (45956646013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P08AtanRatio) = q11EdgeS000G027082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P08AtanH0 : Rat := ((947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G027082P08AtanH1 : Rat := ((12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G027082P08AtanH2 : Rat := ((33173262997695684612474890397686293007219679066955791847084060522764317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G027082P08AtanH3 : Rat := ((62713689896633894457006611815035821873177020551 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G027082P08AtanH4 : Rat := ((829948493496679402639415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G027082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P08AtanP1 : Rat := ((132000832042017219009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G027082P08AtanP2 : Rat := ((17424219659784839736793877669250270942081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G027082P08AtanP3 : Rat := ((2300011492774473039749555945886090854099358910398006131217729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G027082P08AtanP4 : Rat := ((303603430752432516223632511243234024657500018822714889246530032122828111256610561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G027082P08AtanP5 : Rat := ((40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G027082P08AtanP6 : Rat := ((5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G027082P08AtanH6_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 6 0 = q11EdgeS000G027082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P08AtanH5_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 5 1 = q11EdgeS000G027082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-132000832042017219009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH6)) = q11EdgeS000G027082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P08AtanDown ^ 2) 5 0 q11EdgeS000G027082P08AtanH6 q11EdgeS000G027082P08AtanH5 q11EdgeS000G027082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c8f96e0a0692bcd : q11EdgeS000G027082P08AtanH4 = N3.frac (829948493496679402639415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanH4_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 4 2 = q11EdgeS000G027082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH4 = N3.frac (829948493496679402639415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c8f96e0a0692bcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-132000832042017219009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-132000832042017219009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH5) = N3.frac (-132000832042017219009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-132000832042017219009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829948493496679402639415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH5)) = N3.frac (829948493496679402639415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829948493496679402639415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829948493496679402639415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH5)) = q11EdgeS000G027082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P08AtanDown ^ 2) 4 1 q11EdgeS000G027082P08AtanH5 q11EdgeS000G027082P08AtanH4 q11EdgeS000G027082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a17a2808d38a78e0 : q11EdgeS000G027082P08AtanH3 = N3.frac (62713689896633894457006611815035821873177020551) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanH3_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 3 3 = q11EdgeS000G027082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH3 = N3.frac (62713689896633894457006611815035821873177020551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a17a2808d38a78e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P08AtanH4 = N3.frac (829948493496679402639415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c8f96e0a0692bcd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-132000832042017219009 : Int) * (829948493496679402639415 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-12172654632620044222567262963137732523404415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH4) = N3.frac (-12172654632620044222567262963137732523404415) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-12172654632620044222567262963137732523404415 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62713689896633894457006611815035821873177020551 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH4)) = N3.frac (62713689896633894457006611815035821873177020551) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62713689896633894457006611815035821873177020551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62713689896633894457006611815035821873177020551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH4)) = q11EdgeS000G027082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P08AtanDown ^ 2) 3 2 q11EdgeS000G027082P08AtanH4 q11EdgeS000G027082P08AtanH3 q11EdgeS000G027082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b53e799b99cf01a0 : q11EdgeS000G027082P08AtanH2 = N3.frac (33173262997695684612474890397686293007219679066955791847084060522764317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanH2_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 2 4 = q11EdgeS000G027082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH2 = N3.frac (33173262997695684612474890397686293007219679066955791847084060522764317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b53e799b99cf01a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P08AtanH3 = N3.frac (62713689896633894457006611815035821873177020551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a17a2808d38a78e0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-132000832042017219009 : Int) * (62713689896633894457006611815035821873177020551 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-8278259246780722910974437904378396540256572322838689927117460853959 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH3) = N3.frac (-8278259246780722910974437904378396540256572322838689927117460853959) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-8278259246780722910974437904378396540256572322838689927117460853959 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33173262997695684612474890397686293007219679066955791847084060522764317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH3)) = N3.frac (33173262997695684612474890397686293007219679066955791847084060522764317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33173262997695684612474890397686293007219679066955791847084060522764317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33173262997695684612474890397686293007219679066955791847084060522764317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH3)) = q11EdgeS000G027082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P08AtanDown ^ 2) 2 3 q11EdgeS000G027082P08AtanH3 q11EdgeS000G027082P08AtanH2 q11EdgeS000G027082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8db08fb5acfc5bdf : q11EdgeS000G027082P08AtanH1 = N3.frac (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanH1_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 1 5 = q11EdgeS000G027082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH1 = N3.frac (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8db08fb5acfc5bdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P08AtanH2 = N3.frac (33173262997695684612474890397686293007219679066955791847084060522764317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b53e799b99cf01a0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-132000832042017219009 : Int) * (33173262997695684612474890397686293007219679066955791847084060522764317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-4378898317244492708273618554299950315301635723772842704564887043903192392929743337479301853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH2) = N3.frac (-4378898317244492708273618554299950315301635723772842704564887043903192392929743337479301853) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-4378898317244492708273618554299950315301635723772842704564887043903192392929743337479301853 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH2)) = N3.frac (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH2)) = q11EdgeS000G027082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P08AtanDown ^ 2) 1 4 q11EdgeS000G027082P08AtanH2 q11EdgeS000G027082P08AtanH1 q11EdgeS000G027082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_31de58448d2e7ed1 : q11EdgeS000G027082P08AtanH0 = N3.frac (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanH0_exact : hsum (-q11EdgeS000G027082P08AtanDown ^ 2) 0 6 = q11EdgeS000G027082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge8 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (-132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P08AtanH0 = N3.frac (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31de58448d2e7ed1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P08AtanH1 = N3.frac (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8db08fb5acfc5bdf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-132000832042017219009 : Int) * (12535004919268700813288804584938869621131140397810848775804930506891279229363364880077289930601 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-551543692998082461961668075896065859647338380455935665812392704593668632396786419207371913650646923964417542664803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH1) = N3.frac (-551543692998082461961668075896065859647338380455935665812392704593668632396786419207371913650646923964417542664803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-551543692998082461961668075896065859647338380455935665812392704593668632396786419207371913650646923964417542664803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH1)) = N3.frac (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P08AtanDown ^ 2)) * q11EdgeS000G027082P08AtanH1)) = q11EdgeS000G027082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P08AtanDown ^ 2) 0 5 q11EdgeS000G027082P08AtanH1 q11EdgeS000G027082P08AtanH0 q11EdgeS000G027082P08AtanH1_exact hBridge33
theorem q11EdgeS000G027082P08AtanP0_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91e6ac172106f4ad : q11EdgeS000G027082P08AtanP1 = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanP1_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP1 = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_91e6ac172106f4ad
  have hBridge2 : q11EdgeS000G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge10 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (132000832042017219009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08AtanP0 * (q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132000832042017219009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (132000832042017219009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P08AtanP0 * (q11EdgeS000G027082P08AtanDown ^ 2)) = q11EdgeS000G027082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08AtanDown ^ 2) 0 q11EdgeS000G027082P08AtanP0 q11EdgeS000G027082P08AtanP1 q11EdgeS000G027082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_393b8de020ec59be : q11EdgeS000G027082P08AtanP2 = N3.frac (17424219659784839736793877669250270942081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanP2_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP2 = N3.frac (17424219659784839736793877669250270942081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_393b8de020ec59be
  have hBridge2 : q11EdgeS000G027082P08AtanP1 = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_91e6ac172106f4ad
  have hBridge3 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge10 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132000832042017219009 : Int) * (132000832042017219009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (17424219659784839736793877669250270942081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08AtanP1 * (q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (17424219659784839736793877669250270942081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17424219659784839736793877669250270942081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (17424219659784839736793877669250270942081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P08AtanP1 * (q11EdgeS000G027082P08AtanDown ^ 2)) = q11EdgeS000G027082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08AtanDown ^ 2) 1 q11EdgeS000G027082P08AtanP1 q11EdgeS000G027082P08AtanP2 q11EdgeS000G027082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c970302aa1ec5407 : q11EdgeS000G027082P08AtanP3 = N3.frac (2300011492774473039749555945886090854099358910398006131217729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanP3_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP3 = N3.frac (2300011492774473039749555945886090854099358910398006131217729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c970302aa1ec5407
  have hBridge2 : q11EdgeS000G027082P08AtanP2 = N3.frac (17424219659784839736793877669250270942081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_393b8de020ec59be
  have hBridge3 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge10 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17424219659784839736793877669250270942081 : Int) * (132000832042017219009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2300011492774473039749555945886090854099358910398006131217729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08AtanP2 * (q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (2300011492774473039749555945886090854099358910398006131217729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2300011492774473039749555945886090854099358910398006131217729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2300011492774473039749555945886090854099358910398006131217729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P08AtanP2 * (q11EdgeS000G027082P08AtanDown ^ 2)) = q11EdgeS000G027082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08AtanDown ^ 2) 2 q11EdgeS000G027082P08AtanP2 q11EdgeS000G027082P08AtanP3 q11EdgeS000G027082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd687d617ba8e80a : q11EdgeS000G027082P08AtanP4 = N3.frac (303603430752432516223632511243234024657500018822714889246530032122828111256610561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanP4_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP4 = N3.frac (303603430752432516223632511243234024657500018822714889246530032122828111256610561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fd687d617ba8e80a
  have hBridge2 : q11EdgeS000G027082P08AtanP3 = N3.frac (2300011492774473039749555945886090854099358910398006131217729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c970302aa1ec5407
  have hBridge3 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge10 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2300011492774473039749555945886090854099358910398006131217729 : Int) * (132000832042017219009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (303603430752432516223632511243234024657500018822714889246530032122828111256610561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08AtanP3 * (q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (303603430752432516223632511243234024657500018822714889246530032122828111256610561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303603430752432516223632511243234024657500018822714889246530032122828111256610561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (303603430752432516223632511243234024657500018822714889246530032122828111256610561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P08AtanP3 * (q11EdgeS000G027082P08AtanDown ^ 2)) = q11EdgeS000G027082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08AtanDown ^ 2) 3 q11EdgeS000G027082P08AtanP3 q11EdgeS000G027082P08AtanP4 q11EdgeS000G027082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b1f2c53fed2dace : q11EdgeS000G027082P08AtanP5 = N3.frac (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanP5_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP5 = N3.frac (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1b1f2c53fed2dace
  have hBridge2 : q11EdgeS000G027082P08AtanP4 = N3.frac (303603430752432516223632511243234024657500018822714889246530032122828111256610561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fd687d617ba8e80a
  have hBridge3 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge10 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303603430752432516223632511243234024657500018822714889246530032122828111256610561 : Int) * (132000832042017219009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08AtanP4 * (q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P08AtanP4 * (q11EdgeS000G027082P08AtanDown ^ 2)) = q11EdgeS000G027082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08AtanDown ^ 2) 4 q11EdgeS000G027082P08AtanP4 q11EdgeS000G027082P08AtanP5 q11EdgeS000G027082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5dc1c0e6177ed834 : q11EdgeS000G027082P08AtanP6 = N3.frac (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanP6_exact : (q11EdgeS000G027082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P08AtanP6 = N3.frac (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5dc1c0e6177ed834
  have hBridge2 : q11EdgeS000G027082P08AtanP5 = N3.frac (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1b1f2c53fed2dace
  have hBridge3 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11489161503 : Int) * (11489161503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (132000832042017219009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P08AtanDown ^ 2) = (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanDown) := pow_two q11EdgeS000G027082P08AtanDown
  have hBridge10 : (q11EdgeS000G027082P08AtanDown ^ 2) = N3.frac (132000832042017219009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40075905470132050007181712240017558471938136408088710384625451198636668231861833491117576140559354049 : Int) * (132000832042017219009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P08AtanP5 * (q11EdgeS000G027082P08AtanDown ^ 2)) = N3.frac (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P08AtanP5 * (q11EdgeS000G027082P08AtanDown ^ 2)) = q11EdgeS000G027082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P08AtanDown ^ 2) 5 q11EdgeS000G027082P08AtanP5 q11EdgeS000G027082P08AtanP6 q11EdgeS000G027082P08AtanP5_exact hBridge19
def q11EdgeS000G027082P08AtanSeries : QI := ⟨((10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Rat) / (5005 * 2 ^ 494)), ((10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G027082P08AtanShifted : QI := ⟨((10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Rat) / (5005 * 2 ^ 494)), ((10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G027082P08AtanPositive : QI := ⟨((7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G027082P08AtanValue : QI := ⟨((1681178914487 : Rat) / 1099511627776), ((1681178914489 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_76fcf541b685aa9c : q11EdgeS000G027082P08AtanSeries.lo = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27b43067e85a2c63 : q11EdgeS000G027082P08AtanSeries.hi = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanSeries_exact : atser q11EdgeS000G027082P08AtanRatio = q11EdgeS000G027082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P08AtanRatio q11EdgeS000G027082P08AtanDown q11EdgeS000G027082P08AtanUp q11EdgeS000G027082P08AtanH0 q11EdgeS000G027082P08AtanP6 q11EdgeS000G027082P08AtanSeries
    q11EdgeS000G027082P08AtanDown_exact q11EdgeS000G027082P08AtanUp_exact q11EdgeS000G027082P08AtanH0_exact q11EdgeS000G027082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08AtanDown = N3.frac (11489161503) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G027082P08AtanUp = N3.frac (45956646013) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P08AtanH0 = N3.frac (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31de58448d2e7ed1
  have hBridge7 : q11EdgeS000G027082P08AtanP6 = N3.frac (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5dc1c0e6177ed834
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11489161503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11489161503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11489161503 : Int) * (947559230407744073583502734333809641325083887815118874781693417335069011494254843917948409844517635682945068474092957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (10886661031812960203291978871203242082442391712131034557510509539594587738708057258413366561125698235493071594376247754407834371 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanH0) = N3.frac (10886661031812960203291978871203242082442391712131034557510509539594587738708057258413366561125698235493071594376247754407834371) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11489161503 : Int) * (5290052866894659847936111444168795438952916386718089358735579509926617681762289381189196110001761932717684114840403917441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) = N3.frac (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) / (13 : Rat)) = N3.frac (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10886661031812960203291978871203242082442391712131034557510509539594587738708057258413366561125698235493071594376247754407834371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanH0) - ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) / (13 : Rat))) = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10886661031812960203291978871203242082442391712131034557510509539594587738708057258413366561125698235493071594376247754407834371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (60778271747160909081187405607861858391099833579859332774098776861844502224302400355504604306549596459550892499538999677233527473823 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10693447058735291079667586322569199049758674219879706909280623739221087460279643656612125356170239636232400864018499726887207126344046442191920776426783 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanH0) + ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) / (13 : Rat))) = N3.frac (10693447058735291079667586322569199049758674219879706909280623739221087460279643656612125356170239636232400864018499726887207126344046442191920776426783) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45956646013 : Int) * 274877906944 - (11489161503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G027082P08AtanUp - q11EdgeS000G027082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((10693447058735291079667586322569199049758674219879706909280623739221087460279643656612125356170239636232400864018499726887207126344046442191920776426783 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanH0) + ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P08AtanUp - q11EdgeS000G027082P08AtanDown)) = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P08AtanSeries.lo = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76fcf541b685aa9c
  have hBridge52 : q11EdgeS000G027082P08AtanSeries.hi = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27b43067e85a2c63
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanH0) - ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) / (13 : Rat))) = q11EdgeS000G027082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanH0) + ((q11EdgeS000G027082P08AtanDown * q11EdgeS000G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P08AtanUp - q11EdgeS000G027082P08AtanDown)) = q11EdgeS000G027082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_91b57c1a4df3c8db : q11EdgeS000G027082P08AtanShifted.lo = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c55216fea609169b : q11EdgeS000G027082P08AtanShifted.hi = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanShifted_exact : atanS q11EdgeS000G027082P08AtanReduced = q11EdgeS000G027082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P08AtanReduced q11EdgeS000G027082P08AtanRatio q11EdgeS000G027082P08AtanIndex q11EdgeS000G027082P08AtanSeries q11EdgeS000G027082P08AtanShifted
    q11EdgeS000G027082P08AtanIndex_exact q11EdgeS000G027082P08AtanRatio_exact q11EdgeS000G027082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08AtanSeries.lo = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76fcf541b685aa9c
  have hBridge5 : q11EdgeS000G027082P08AtanSeries.hi = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27b43067e85a2c63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P08AtanSeries.lo) = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P08AtanSeries.hi) = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P08AtanShifted.lo = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91b57c1a4df3c8db
  have hBridge17 : q11EdgeS000G027082P08AtanShifted.hi = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c55216fea609169b
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P08AtanSeries.lo) = q11EdgeS000G027082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P08AtanSeries.hi) = q11EdgeS000G027082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7590bc722f33f64e : q11EdgeS000G027082P08AtanPositive.lo = N3.frac (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d0a08de2c04aea2 : q11EdgeS000G027082P08AtanPositive.hi = N3.frac (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P08AtanPositive_exact : atanP q11EdgeS000G027082P08AtanMagnitude = q11EdgeS000G027082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P08AtanMagnitude q11EdgeS000G027082P08AtanReduced q11EdgeS000G027082P08AtanShifted q11EdgeS000G027082P08AtanPositive
    q11EdgeS000G027082P08AtanReduced_exact q11EdgeS000G027082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08AtanMagnitude = N3.frac (361180278394348139719) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (361180278394348139719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346083908531848139718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P08AtanShifted.lo = N3.frac (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91b57c1a4df3c8db
  have hBridge24 : q11EdgeS000G027082P08AtanShifted.hi = N3.frac (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c55216fea609169b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (10693447058968112059833955121749958451901359832323865309935985460290454400881186033380608978970085153597033609338923177808126308459716245785598623036703 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P08AtanShifted.hi) = N3.frac (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (10693447058735291032868317077255299057244371901826075948133751882729401224223585472991858643457391362493855547975310453033019901699016690722104621583073 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P08AtanShifted.lo) = N3.frac (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P08AtanPositive.lo = N3.frac (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7590bc722f33f64e
  have hBridge46 : q11EdgeS000G027082P08AtanPositive.hi = N3.frac (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d0a08de2c04aea2
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P08AtanShifted.hi) = q11EdgeS000G027082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P08AtanShifted.lo) = q11EdgeS000G027082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P08AtanValue_exact : atanI q11EdgeS000G027082P08AtanArgument = q11EdgeS000G027082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P08AtanArgument q11EdgeS000G027082P08AtanMagnitude q11EdgeS000G027082P08AtanPositive q11EdgeS000G027082P08AtanValue
    q11EdgeS000G027082P08AtanMagnitude_exact q11EdgeS000G027082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08AtanArgument = N3.frac (361180278394348139719) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (361180278394348139719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361180278394348139719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P08AtanPositive.lo = N3.frac (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7590bc722f33f64e
  have hBridge10 : q11EdgeS000G027082P08AtanPositive.hi = N3.frac (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d0a08de2c04aea2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1681178914487 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1589982652938869959842995572577166189323285994099725107876594296187830972882513858002227702779179601591551687455164235167522248859238836624478606125709442032894738432 rfl
  have hInt13 : (7465624288672849097293791775191029194361605408320848119270625897301530500482832503678362525340984412908384432428390158338176257111116395940334694680803633843357337757 : Int) * 1099511627776 < ((1681178914487 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3292627189039736639552283844646207985761630788412206332764055885976227012365275807217188561543563309550615122001910810954889350601647997112390872274290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P08AtanPositive.lo) = N3.frac (1681178914487) 1099511627776 := root129_rdn_cert (1681178914487 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1681178914489 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1589983661233112399073434936937905584839472715624261556555093571564746302169581217201220580009909812827757070109172480644601656212732997641956778358469607343075098623 rfl
  have hInt17 : (7465624288677289805992933943596758473747150453373307713263921452465788712233490599262124983226678732921477555264660182494242361673094069203011076131126828693194028899 : Int) * 1099511627776 ≤ (1681178914489 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3292626180745494200321844480285468590245444066887669884085556610599311683078208448018195684312833098314409739347902565477809943248153836094912700041530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G027082P08AtanPositive.hi) = N3.frac (1681178914489) 1099511627776 := root129_rup_cert (1681178914489 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P08AtanValue.lo = N3.frac (1681178914487) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G027082P08AtanValue.hi = N3.frac (1681178914489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681178914487 : Int) * 1099511627776 = (1681178914487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P08AtanPositive.lo) = q11EdgeS000G027082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681178914489 : Int) * 1099511627776 = (1681178914489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P08AtanPositive.hi) = q11EdgeS000G027082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P08 : EV := ⟨⟨((-1004608564705 : Rat) / 1099511627776), ((-1004608562713 : Rat) / 1099511627776)⟩, ⟨((79824863379 : Rat) / 549755813888), ((319299456963 : Rat) / 2199023255552)⟩, ⟨((1681178914487 : Rat) / 1099511627776), ((1681178914489 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082P08AtU_exact : edge q11EdgeS000G027082P08U q11EdgeS000G027082Y = q11EdgeS000G027082P08 := by
  refine q11Edge082_exact q11EdgeS000G027082P08U q11EdgeS000G027082Y q11EdgeS000G027082P08LogArgument q11EdgeS000G027082P08AtanArgument q11EdgeS000G027082P08LogValue q11EdgeS000G027082P08AtanValue q11EdgeS000G027082P08
    q11EdgeS000G027082P08LogArgument_exact q11EdgeS000G027082P08AtanArgument_exact q11EdgeS000G027082P08LogValue_exact q11EdgeS000G027082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P08U = N3.frac (361180278394348139719) (312639066994466405000) := rfl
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
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (361180278394348139719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361180278394348139719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P08LogValue.lo = N3.frac (79824863379) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G027082P08LogValue.hi = N3.frac (319299456963) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79824863379 : Int) * (549755813888 : Int) = (79824863379 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) = N3.frac (79824863379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319299456963 : Int) * (2199023255552 : Int) = (319299456963 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) = N3.frac (319299456963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P08AtanValue.lo = N3.frac (1681178914487) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G027082P08AtanValue.hi = N3.frac (1681178914489) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79824863379 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469930950509 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) - (1 : Rat)) = N3.frac (-469930950509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (361180278394348139719 : Int) * (-469930950509 : Int) * (171875144728727836473048432640000 : Int) = (-169729791530961257631605606166971 : Int) * 312639066994466405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169729791530961257631605606166971) (171875144728727836473048432640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21271676327812851048644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (1681178914487 : Int) * (21271676327812851048644608 : Int) = (1570525909537871995546875 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.lo) = N3.frac (1570525909537871995546875) (21271676327812851048644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21271676327812851048644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169729791530961257631605606166971 : Int) * 21271676327812851048644608 + (1570525909537871995546875 : Int) * 171875144728727836473048432640000) * (171875144728727836473048432640000 : Int) = (-157039942181895251907586856166971 : Int) * 171875144728727836473048432640000 * 21271676327812851048644608 := rfl
  have hBridge57 : ((q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.lo)) = N3.frac (-157039942181895251907586856166971) (171875144728727836473048432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319299456963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879723798589 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879723798589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (361180278394348139719 : Int) * (-1879723798589 : Int) * (687500578914911345892193730560000 : Int) = (-678919164878856610901104387056491 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) - (1 : Rat))) = N3.frac (-678919164878856610901104387056491) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1681178914489 : Int) * (2148439309109097955913105408 : Int) = (158623116863513776173515625 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.hi) = N3.frac (158623116863513776173515625) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-678919164878856610901104387056491 : Int) * 2148439309109097955913105408 + (158623116863513776173515625 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (-628159767482532202525579387056491 : Int) * 687500578914911345892193730560000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.hi)) = N3.frac (-628159767482532202525579387056491) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171875144728727836473048432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1004608564705 : Int) * 171875144728727836473048432640000 ≤ (-157039942181895251907586856166971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126844878132741982171605713813504 rfl
  have hInt80 : (-157039942181895251907586856166971 : Int) * 1099511627776 < ((-1004608564705 : Int)+1) * 171875144728727836473048432640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45030266595985854301442718826495 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.lo))) = N3.frac (-1004608564705) 1099511627776 := root129_rdn_cert (-1004608564705 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1004608562713 : Int)-1) * 687500578914911345892193730560000 < (-628159767482532202525579387056491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639365254249761510328613663145983 rfl
  have hInt84 : (-628159767482532202525579387056491 : Int) * 1099511627776 ≤ (-1004608562713 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48135324665149835563580067414016 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.hi))) = N3.frac (-1004608562713) 1099511627776 := root129_rup_cert (-1004608562713 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P08.g.lo = N3.frac (-1004608564705) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1004608564705 : Int) * 1099511627776 = (-1004608564705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.lo))) = q11EdgeS000G027082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P08.g.hi = N3.frac (-1004608562713) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1004608562713 : Int) * 1099511627776 = (-1004608562713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P08AtanValue.hi))) = q11EdgeS000G027082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P08.l.lo = N3.frac (79824863379) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79824863379 : Int) * 549755813888 = (79824863379 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.lo) = q11EdgeS000G027082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P08.l.hi = N3.frac (319299456963) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319299456963 : Int) * 2199023255552 = (319299456963 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P08LogValue.hi) = q11EdgeS000G027082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P08.a.lo = N3.frac (1681178914487) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681178914487 : Int) * 1099511627776 = (1681178914487 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G027082P08AtanValue.lo = q11EdgeS000G027082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P08.a.hi = N3.frac (1681178914489) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681178914489 : Int) * 1099511627776 = (1681178914489 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082P08AtanValue.hi = q11EdgeS000G027082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P08_exact : edge (q11EdgeS000G027082X - pinnedEdge 8) q11EdgeS000G027082Y = q11EdgeS000G027082P08 := by
  rw [q11EdgeS000G027082P08U_exact]
  exact q11EdgeS000G027082P08AtU_exact

end Li2Lean.P0.Q11Data
end
