/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P02U : Rat := ((9531540483488305990829 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082P02LogArgument : Rat := ((90868794829186814086497023201493491432107241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082P02AtanArgument : Rat := ((9531540483488305990829 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082P02U_exact : q11EdgeS000G015082X - pinnedEdge 2 = q11EdgeS000G015082P02U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (16 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (9531540483488305990829 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 2) = N3.frac (9531540483488305990829) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P02U = N3.frac (9531540483488305990829) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531540483488305990829 : Int) * 5000706731023829605000 = (9531540483488305990829 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 2) = q11EdgeS000G015082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P02LogArgument_exact : q11EdgeS000G015082P02U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P02LogArgument := by
  have hBridge1 : q11EdgeS000G015082P02U = N3.frac (9531540483488305990829) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531540483488305990829 : Int) * (9531540483488305990829 : Int) * (25007067809707036093241710360074456025000000 : Int) = (90850263988376489928594523201493491432107241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082P02U * q11EdgeS000G015082P02U) = N3.frac (90850263988376489928594523201493491432107241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02U ^ 2) = (q11EdgeS000G015082P02U * q11EdgeS000G015082P02U) := pow_two q11EdgeS000G015082P02U
  have hBridge8 : (q11EdgeS000G015082P02U ^ 2) = N3.frac (90850263988376489928594523201493491432107241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90850263988376489928594523201493491432107241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (90868794829186814086497023201493491432107241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P02U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (90868794829186814086497023201493491432107241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P02LogArgument = N3.frac (90868794829186814086497023201493491432107241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90868794829186814086497023201493491432107241 : Int) * 25007067809707036093241710360074456025000000 = (90868794829186814086497023201493491432107241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P02U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P02AtanArgument_exact : q11EdgeS000G015082P02U / q11EdgeS000G015082Y = q11EdgeS000G015082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P02U = N3.frac (9531540483488305990829) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531540483488305990829 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (9531540483488305990829 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P02U / q11EdgeS000G015082Y) = N3.frac (9531540483488305990829) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P02AtanArgument = N3.frac (9531540483488305990829) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531540483488305990829 : Int) * 136128030950000000000 = (9531540483488305990829 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P02U / q11EdgeS000G015082Y) = q11EdgeS000G015082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P02LogK : Int := 2
def q11EdgeS000G015082P02LogDown : Rat := ((998830583387 : Rat) / 1099511627776)
def q11EdgeS000G015082P02LogUp : Rat := ((249707645847 : Rat) / 274877906944)
def q11EdgeS000G015082P02LogY : Rat := ((-100681044389 : Rat) / 2098342211163)
theorem q11EdgeS000G015082P02LogK_exact : logRed q11EdgeS000G015082P02LogArgument = q11EdgeS000G015082P02LogK := by
  have hBridge1 : q11EdgeS000G015082P02LogArgument = N3.frac (90868794829186814086497023201493491432107241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5677037757181067227232880893499384916753639 : Int) * 90868794829186814086497023201493491432107241 + (20628791152979112953634009795906057174714345 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P02LogArgument.num = (90868794829186814086497023201493491432107241 : Int) ∧ q11EdgeS000G015082P02LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-5677037757181067227232880893499384916753639) (20628791152979112953634009795906057174714345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90868794829186814086497023201493491432107241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90868794829186814086497023201493491432107241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90868794829186814086497023201493491432107241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90868794829186814086497023201493491432107241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (90868794829186814086497023201493491432107241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P02LogArgument / pow2z (2 : Int)) = N3.frac (90868794829186814086497023201493491432107241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100028271238828144372966841440297824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100028271238828144372966841440297824099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90868794829186814086497023201493491432107241 : Int) * 3 ≤ (4 : Int) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127506700467752135232376296156710822103678277 rfl
  have hBridge42 : (q11EdgeS000G015082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100028271238828144372966841440297824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100028271238828144372966841440297824099999999 rfl
  have hInt45 : (2 : Int) * 100028271238828144372966841440297824100000000 ≤ (90868794829186814086497023201493491432107241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72549842009904153513557386723884826096321723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90868794829186814086497023201493491432107241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G015082P02LogDown_exact : rdn (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK) = q11EdgeS000G015082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogArgument = N3.frac (90868794829186814086497023201493491432107241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90868794829186814086497023201493491432107241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (90868794829186814086497023201493491432107241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK) = N3.frac (90868794829186814086497023201493491432107241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100028271238828144372966841440297824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998830583387 : Int) * 100028271238828144372966841440297824100000000 ≤ (90868794829186814086497023201493491432107241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10777180354696894233144621956033715006326016 rfl
  have hInt18 : (90868794829186814086497023201493491432107241 : Int) * 1099511627776 < ((998830583387 : Int)+1) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89251090884131250139822219484264109093673983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK)) = N3.frac (998830583387) 1099511627776 := root129_rdn_cert (998830583387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P02LogDown = N3.frac (998830583387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998830583387 : Int) * 1099511627776 = (998830583387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK)) = q11EdgeS000G015082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P02LogUp_exact : rup (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK) = q11EdgeS000G015082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogArgument = N3.frac (90868794829186814086497023201493491432107241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90868794829186814086497023201493491432107241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (90868794829186814086497023201493491432107241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK) = N3.frac (90868794829186814086497023201493491432107241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100028271238828144372966841440297824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998830583388 : Int)-1) * 100028271238828144372966841440297824100000000 < (90868794829186814086497023201493491432107241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10777180354696894233144621956033715006326015 rfl
  have hInt18 : (90868794829186814086497023201493491432107241 : Int) * 1099511627776 ≤ (998830583388 : Int) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89251090884131250139822219484264109093673984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK)) = N3.frac (998830583388) 1099511627776 := root129_rup_cert (998830583388 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P02LogUp = N3.frac (249707645847) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998830583388 : Int) * 274877906944 = (249707645847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P02LogArgument / pow2z q11EdgeS000G015082P02LogK)) = q11EdgeS000G015082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P02LogY_exact : logCoordinate q11EdgeS000G015082P02LogDown = q11EdgeS000G015082P02LogY := by
  have hBridge1 : q11EdgeS000G015082P02LogDown = N3.frac (998830583387) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998830583387 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100681044389 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P02LogDown - (1 : Rat)) = N3.frac (-100681044389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998830583387 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098342211163 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P02LogDown + (1 : Rat)) = N3.frac (2098342211163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100681044389 : Int) * 1099511627776 * (2098342211163 : Int) = (-100681044389 : Int) * 1099511627776 * (2098342211163 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P02LogDown - (1 : Rat)) / (q11EdgeS000G015082P02LogDown + (1 : Rat))) = N3.frac (-100681044389) (2098342211163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P02LogDown = ((q11EdgeS000G015082P02LogDown - (1 : Rat)) / (q11EdgeS000G015082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P02LogDown = N3.frac (-100681044389) (2098342211163) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt23 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100681044389 : Int) * 2098342211163 = (-100681044389 : Int) * 2098342211163 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P02LogDown = q11EdgeS000G015082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P02LogH0 : Rat := ((70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572 : Rat) / 70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985)
def q11EdgeS000G015082P02LogH1 : Rat := ((5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547 : Rat) / 16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065)
def q11EdgeS000G015082P02LogH2 : Rat := ((731511195366019017857702899196192510827402738577238306970984588480131091552 : Rat) / 3651540510628995173832899493065362378367657482241363029750269310983761240385)
def q11EdgeS000G015082P02LogH3 : Rat := ((23737438820685938314835686685607756015052676809295 : Rat) / 165864515492914450161522429624891103119972707915733)
def q11EdgeS000G015082P02LogH4 : Rat := ((599070005443531444387508 : Rat) / 5381493376292523211104251)
def q11EdgeS000G015082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P02LogP1 : Rat := ((10136672699259788383321 : Rat) / 4403040035148428081812569)
def q11EdgeS000G015082P02LogP2 : Rat := ((102752133411918724226522145310866538830989041 : Rat) / 19386761551119870798100024241870388676360446379761)
def q11EdgeS000G015082P02LogP3 : Rat := ((1041564745547296063695762995211028736521424646169389171216858185161 : Rat) / 85360687261457030037652195941787691961841343740707187708447854022997016009)
def q11EdgeS000G015082P02LogP4 : Rat := ((10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681 : Rat) / 375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121)
def q11EdgeS000G015082P02LogP5 : Rat := ((107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601 : Rat) / 1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849)
def q11EdgeS000G015082P02LogP6 : Rat := ((1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921 : Rat) / 7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081)
theorem q11EdgeS000G015082P02LogH6_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 6 0 = q11EdgeS000G015082P02LogH6 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P02LogH5_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 5 1 = q11EdgeS000G015082P02LogH5 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10136672699259788383321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403040035148428081812569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH6)) = q11EdgeS000G015082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 5 0 q11EdgeS000G015082P02LogH6 q11EdgeS000G015082P02LogH5 q11EdgeS000G015082P02LogH6_exact hBridge32
theorem q11EdgeS000G015082P02LogH4_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 4 2 = q11EdgeS000G015082P02LogH4 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH4 = N3.frac (599070005443531444387508) (5381493376292523211104251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48433440386632708899938259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10136672699259788383321 : Int) * (1 : Int) * (48433440386632708899938259 : Int) = (10136672699259788383321 : Int) * 4403040035148428081812569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH5) = N3.frac (10136672699259788383321) (48433440386632708899938259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48433440386632708899938259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5381493376292523211104251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48433440386632708899938259 + (10136672699259788383321 : Int) * 9) * (5381493376292523211104251 : Int) = (599070005443531444387508 : Int) * 9 * 48433440386632708899938259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH5)) = N3.frac (599070005443531444387508) (5381493376292523211104251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5381493376292523211104251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5381493376292523211104251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (599070005443531444387508 : Int) * 5381493376292523211104251 = (599070005443531444387508 : Int) * 5381493376292523211104251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH5)) = q11EdgeS000G015082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 4 1 q11EdgeS000G015082P02LogH5 q11EdgeS000G015082P02LogH4 q11EdgeS000G015082P02LogH5_exact hBridge32
theorem q11EdgeS000G015082P02LogH3_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 3 3 = q11EdgeS000G015082P02LogH3 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH3 = N3.frac (23737438820685938314835686685607756015052676809295) (165864515492914450161522429624891103119972707915733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P02LogH4 = N3.frac (599070005443531444387508) (5381493376292523211104251) := rfl
  have hInt19 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5381493376292523211104251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23694930784702064308788918517841586159996101130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10136672699259788383321 : Int) * (599070005443531444387508 : Int) * (23694930784702064308788918517841586159996101130819 : Int) = (6072576569124858006681166823738550722367954068 : Int) * 4403040035148428081812569 * 5381493376292523211104251 := rfl
  have hBridge23 : ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH4) = N3.frac (6072576569124858006681166823738550722367954068) (23694930784702064308788918517841586159996101130819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23694930784702064308788918517841586159996101130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165864515492914450161522429624891103119972707915733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23694930784702064308788918517841586159996101130819 + (6072576569124858006681166823738550722367954068 : Int) * 7) * (165864515492914450161522429624891103119972707915733 : Int) = (23737438820685938314835686685607756015052676809295 : Int) * 7 * 23694930784702064308788918517841586159996101130819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH4)) = N3.frac (23737438820685938314835686685607756015052676809295) (165864515492914450161522429624891103119972707915733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165864515492914450161522429624891103119972707915733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165864515492914450161522429624891103119972707915733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23737438820685938314835686685607756015052676809295 : Int) * 165864515492914450161522429624891103119972707915733 = (23737438820685938314835686685607756015052676809295 : Int) * 165864515492914450161522429624891103119972707915733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH4)) = q11EdgeS000G015082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 3 2 q11EdgeS000G015082P02LogH4 q11EdgeS000G015082P02LogH3 q11EdgeS000G015082P02LogH4_exact hBridge32
theorem q11EdgeS000G015082P02LogH2_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 2 4 = q11EdgeS000G015082P02LogH2 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH2 = N3.frac (731511195366019017857702899196192510827402738577238306970984588480131091552) (3651540510628995173832899493065362378367657482241363029750269310983761240385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P02LogH3 = N3.frac (23737438820685938314835686685607756015052676809295) (165864515492914450161522429624891103119972707915733) := rfl
  have hInt19 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165864515492914450161522429624891103119972707915733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (730308102125799034766579898613072475673531496448272605950053862196752248077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10136672699259788383321 : Int) * (23737438820685938314835686685607756015052676809295 : Int) * (730308102125799034766579898613072475673531496448272605950053862196752248077 : Int) = (240618648043996618224600116624007030774248425793140204186145256675768695 : Int) * 4403040035148428081812569 * 165864515492914450161522429624891103119972707915733 := rfl
  have hBridge23 : ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH3) = N3.frac (240618648043996618224600116624007030774248425793140204186145256675768695) (730308102125799034766579898613072475673531496448272605950053862196752248077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (730308102125799034766579898613072475673531496448272605950053862196752248077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3651540510628995173832899493065362378367657482241363029750269310983761240385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 730308102125799034766579898613072475673531496448272605950053862196752248077 + (240618648043996618224600116624007030774248425793140204186145256675768695 : Int) * 5) * (3651540510628995173832899493065362378367657482241363029750269310983761240385 : Int) = (731511195366019017857702899196192510827402738577238306970984588480131091552 : Int) * 5 * 730308102125799034766579898613072475673531496448272605950053862196752248077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH3)) = N3.frac (731511195366019017857702899196192510827402738577238306970984588480131091552) (3651540510628995173832899493065362378367657482241363029750269310983761240385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3651540510628995173832899493065362378367657482241363029750269310983761240385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3651540510628995173832899493065362378367657482241363029750269310983761240385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (731511195366019017857702899196192510827402738577238306970984588480131091552 : Int) * 3651540510628995173832899493065362378367657482241363029750269310983761240385 = (731511195366019017857702899196192510827402738577238306970984588480131091552 : Int) * 3651540510628995173832899493065362378367657482241363029750269310983761240385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH3)) = q11EdgeS000G015082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 2 3 q11EdgeS000G015082P02LogH3 q11EdgeS000G015082P02LogH2 q11EdgeS000G015082P02LogH3_exact hBridge32
theorem q11EdgeS000G015082P02LogH1_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 1 5 = q11EdgeS000G015082P02LogH1 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH1 = N3.frac (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547) (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P02LogH2 = N3.frac (731511195366019017857702899196192510827402738577238306970984588480131091552) (3651540510628995173832899493065362378367657482241363029750269310983761240385) := rfl
  have hInt19 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3651540510628995173832899493065362378367657482241363029750269310983761240385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10136672699259788383321 : Int) * (731511195366019017857702899196192510827402738577238306970984588480131091552 : Int) * (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) = (7415089563269618401458320712644186534261308724000264394610109602653237950373087675652441120804192 : Int) * 4403040035148428081812569 * 3651540510628995173832899493065362378367657482241363029750269310983761240385 := rfl
  have hBridge23 : ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH2) = N3.frac (7415089563269618401458320712644186534261308724000264394610109602653237950373087675652441120804192) (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 + (7415089563269618401458320712644186534261308724000264394610109602653237950373087675652441120804192 : Int) * 3) * (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) = (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547 : Int) * 3 * 16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH2)) = N3.frac (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547) (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547 : Int) * 16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 = (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547 : Int) * 16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH2)) = q11EdgeS000G015082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 1 4 q11EdgeS000G015082P02LogH2 q11EdgeS000G015082P02LogH1 q11EdgeS000G015082P02LogH2_exact hBridge32
theorem q11EdgeS000G015082P02LogH0_exact : hsum (q11EdgeS000G015082P02LogY ^ 2) 0 6 = q11EdgeS000G015082P02LogH0 := by
  have hBridge1 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt2 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge6 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge8 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P02LogH0 = N3.frac (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572) (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P02LogH1 = N3.frac (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547) (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065) := rfl
  have hInt19 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10136672699259788383321 : Int) * (5366708108985202930355322102675832883055395874406453167041789441039628729643730521110415487295270547 : Int) * (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) = (54400563573246431562496558870733510917896464057559258396872299247808361559810228567021201574995410006772735103374437346587 : Int) * 4403040035148428081812569 * 16077879058265799935861591345889566089563403697047358707941537994310926475080072300304289138523399065 := rfl
  have hBridge23 : ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH1) = N3.frac (54400563573246431562496558870733510917896464057559258396872299247808361559810228567021201574995410006772735103374437346587) (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 + (54400563573246431562496558870733510917896464057559258396872299247808361559810228567021201574995410006772735103374437346587 : Int) * 1) * (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) = (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572 : Int) * 1 * 70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH1)) = N3.frac (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572) (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572 : Int) * 70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 = (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572 : Int) * 70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P02LogY ^ 2) * q11EdgeS000G015082P02LogH1)) = q11EdgeS000G015082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 0 5 q11EdgeS000G015082P02LogH1 q11EdgeS000G015082P02LogH0 q11EdgeS000G015082P02LogH1_exact hBridge32
theorem q11EdgeS000G015082P02LogP0_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P02LogP0 := by
  have hBridge1 : q11EdgeS000G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P02LogP1_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P02LogP1 := by
  have hBridge1 : q11EdgeS000G015082P02LogP1 = N3.frac (10136672699259788383321) (4403040035148428081812569) := rfl
  have hBridge2 : q11EdgeS000G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt4 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge8 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge10 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10136672699259788383321 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 1 * 4403040035148428081812569 := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogP0 * (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10136672699259788383321 : Int) * 4403040035148428081812569 = (10136672699259788383321 : Int) * 4403040035148428081812569 := rfl
  have hBridge19 : (q11EdgeS000G015082P02LogP0 * (q11EdgeS000G015082P02LogY ^ 2)) = q11EdgeS000G015082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 0 q11EdgeS000G015082P02LogP0 q11EdgeS000G015082P02LogP1 q11EdgeS000G015082P02LogP0_exact hBridge19
theorem q11EdgeS000G015082P02LogP2_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P02LogP2 := by
  have hBridge1 : q11EdgeS000G015082P02LogP2 = N3.frac (102752133411918724226522145310866538830989041) (19386761551119870798100024241870388676360446379761) := rfl
  have hBridge2 : q11EdgeS000G015082P02LogP1 = N3.frac (10136672699259788383321) (4403040035148428081812569) := rfl
  have hBridge3 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt4 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge8 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge10 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge9.trans hBridge8
  have hInt11 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19386761551119870798100024241870388676360446379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10136672699259788383321 : Int) * (10136672699259788383321 : Int) * (19386761551119870798100024241870388676360446379761 : Int) = (102752133411918724226522145310866538830989041 : Int) * 4403040035148428081812569 * 4403040035148428081812569 := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogP1 * (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (102752133411918724226522145310866538830989041) (19386761551119870798100024241870388676360446379761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19386761551119870798100024241870388676360446379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19386761551119870798100024241870388676360446379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102752133411918724226522145310866538830989041 : Int) * 19386761551119870798100024241870388676360446379761 = (102752133411918724226522145310866538830989041 : Int) * 19386761551119870798100024241870388676360446379761 := rfl
  have hBridge19 : (q11EdgeS000G015082P02LogP1 * (q11EdgeS000G015082P02LogY ^ 2)) = q11EdgeS000G015082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 1 q11EdgeS000G015082P02LogP1 q11EdgeS000G015082P02LogP2 q11EdgeS000G015082P02LogP1_exact hBridge19
theorem q11EdgeS000G015082P02LogP3_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P02LogP3 := by
  have hBridge1 : q11EdgeS000G015082P02LogP3 = N3.frac (1041564745547296063695762995211028736521424646169389171216858185161) (85360687261457030037652195941787691961841343740707187708447854022997016009) := rfl
  have hBridge2 : q11EdgeS000G015082P02LogP2 = N3.frac (102752133411918724226522145310866538830989041) (19386761551119870798100024241870388676360446379761) := rfl
  have hBridge3 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt4 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge8 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge10 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge9.trans hBridge8
  have hInt11 : (19386761551119870798100024241870388676360446379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85360687261457030037652195941787691961841343740707187708447854022997016009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102752133411918724226522145310866538830989041 : Int) * (10136672699259788383321 : Int) * (85360687261457030037652195941787691961841343740707187708447854022997016009 : Int) = (1041564745547296063695762995211028736521424646169389171216858185161 : Int) * 19386761551119870798100024241870388676360446379761 * 4403040035148428081812569 := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogP2 * (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (1041564745547296063695762995211028736521424646169389171216858185161) (85360687261457030037652195941787691961841343740707187708447854022997016009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85360687261457030037652195941787691961841343740707187708447854022997016009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85360687261457030037652195941787691961841343740707187708447854022997016009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041564745547296063695762995211028736521424646169389171216858185161 : Int) * 85360687261457030037652195941787691961841343740707187708447854022997016009 = (1041564745547296063695762995211028736521424646169389171216858185161 : Int) * 85360687261457030037652195941787691961841343740707187708447854022997016009 := rfl
  have hBridge19 : (q11EdgeS000G015082P02LogP2 * (q11EdgeS000G015082P02LogY ^ 2)) = q11EdgeS000G015082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 2 q11EdgeS000G015082P02LogP2 q11EdgeS000G015082P02LogP3 q11EdgeS000G015082P02LogP2_exact hBridge19
theorem q11EdgeS000G015082P02LogP4_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P02LogP4 := by
  have hBridge1 : q11EdgeS000G015082P02LogP4 = N3.frac (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681) (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121) := rfl
  have hBridge2 : q11EdgeS000G015082P02LogP3 = N3.frac (1041564745547296063695762995211028736521424646169389171216858185161) (85360687261457030037652195941787691961841343740707187708447854022997016009) := rfl
  have hBridge3 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt4 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge8 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge10 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge9.trans hBridge8
  have hInt11 : (85360687261457030037652195941787691961841343740707187708447854022997016009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1041564745547296063695762995211028736521424646169389171216858185161 : Int) * (10136672699259788383321 : Int) * (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 : Int) = (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681 : Int) * 85360687261457030037652195941787691961841343740707187708447854022997016009 * 4403040035148428081812569 := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogP3 * (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681) (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681 : Int) * 375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 = (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681 : Int) * 375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 := rfl
  have hBridge19 : (q11EdgeS000G015082P02LogP3 * (q11EdgeS000G015082P02LogY ^ 2)) = q11EdgeS000G015082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 3 q11EdgeS000G015082P02LogP3 q11EdgeS000G015082P02LogP4 q11EdgeS000G015082P02LogP3_exact hBridge19
theorem q11EdgeS000G015082P02LogP5_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P02LogP5 := by
  have hBridge1 : q11EdgeS000G015082P02LogP5 = N3.frac (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601) (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849) := rfl
  have hBridge2 : q11EdgeS000G015082P02LogP4 = N3.frac (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681) (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121) := rfl
  have hBridge3 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt4 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge8 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge10 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge9.trans hBridge8
  have hInt11 : (375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10558000920700744243504886573260572046124639260101156319488233042384707273762902262099681 : Int) * (10136672699259788383321 : Int) * (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 : Int) = (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601 : Int) * 375846523439979738760400836657158687807975670840068125640191797269606073443430261565554811030417121 * 4403040035148428081812569 := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogP4 * (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601) (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601 : Int) * 1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 = (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601 : Int) * 1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 := rfl
  have hBridge19 : (q11EdgeS000G015082P02LogP4 * (q11EdgeS000G015082P02LogY ^ 2)) = q11EdgeS000G015082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 4 q11EdgeS000G015082P02LogP4 q11EdgeS000G015082P02LogP5 q11EdgeS000G015082P02LogP4_exact hBridge19
theorem q11EdgeS000G015082P02LogP6_exact : (q11EdgeS000G015082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P02LogP6 := by
  have hBridge1 : q11EdgeS000G015082P02LogP6 = N3.frac (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921) (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081) := rfl
  have hBridge2 : q11EdgeS000G015082P02LogP5 = N3.frac (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601) (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849) := rfl
  have hBridge3 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hInt4 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge8 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge10 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge9.trans hBridge8
  have hInt11 : (1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107022999691626944112407867669723735710705043178625316318733698551653322705223146732415872548244828937939820601 : Int) * (10136672699259788383321 : Int) * (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 : Int) = (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921 : Int) * 1654867289777582887881005101457153783087199937400288742432092441133563111774567427026379563227144227024062988143749810593849 * 4403040035148428081812569 := rfl
  have hBridge15 : (q11EdgeS000G015082P02LogP5 * (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921) (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921 : Int) * 7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 = (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921 : Int) * 7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 := rfl
  have hBridge19 : (q11EdgeS000G015082P02LogP5 * (q11EdgeS000G015082P02LogY ^ 2)) = q11EdgeS000G015082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02LogY ^ 2) 5 q11EdgeS000G015082P02LogP5 q11EdgeS000G015082P02LogP6 q11EdgeS000G015082P02LogP5_exact hBridge19
def q11EdgeS000G015082P02LogPositive : QI := ⟨((709326921433 : Rat) / 549755813888), ((354663460717 : Rat) / 274877906944)⟩
theorem q11EdgeS000G015082P02LogPositive_exact : logPos q11EdgeS000G015082P02LogArgument q11EdgeS000G015082P02LogK = q11EdgeS000G015082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P02LogArgument q11EdgeS000G015082P02LogK q11EdgeS000G015082P02LogDown q11EdgeS000G015082P02LogUp q11EdgeS000G015082P02LogY q11EdgeS000G015082P02LogH0 q11EdgeS000G015082P02LogP6 q11EdgeS000G015082P02LogPositive
    q11EdgeS000G015082P02LogDown_exact q11EdgeS000G015082P02LogUp_exact q11EdgeS000G015082P02LogY_exact q11EdgeS000G015082P02LogH0_exact q11EdgeS000G015082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02LogDown = N3.frac (998830583387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P02LogUp = N3.frac (249707645847) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G015082P02LogY = N3.frac (-100681044389) (2098342211163) := rfl
  have hBridge7 : q11EdgeS000G015082P02LogH0 = N3.frac (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572) (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985) := rfl
  have hBridge8 : q11EdgeS000G015082P02LogP6 = N3.frac (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921) (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998830583387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998830583386 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098342211163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098342211162 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100681044389 : Int) * 1 < (0 : Int) * 2098342211163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100681044388 rfl
  have hBridge16 : q11EdgeS000G015082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082P02LogY) = N3.frac (100681044389) (2098342211163) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100681044389) (2098342211163))
  have hInt18 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100681044389 : Int) * (70845945737392069968694381454537867565203671563958799906880826725516897031916305718028813628513942899369467227919338557194572 : Int) * (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) = (-7132843807567056333614712859599225429813674208556712985991837582084784229039907925729753502513420441156828690085427705388425918841856508 : Int) * 2098342211163 * 70791545173818823537131884895667134054285775099901240648483954426269088670356495489461792426938947489362694492815964119847985 := rfl
  have hBridge22 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0) = N3.frac (-7132843807567056333614712859599225429813674208556712985991837582084784229039907925729753502513420441156828690085427705388425918841856508) (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7132843807567056333614712859599225429813674208556712985991837582084784229039907925729753502513420441156828690085427705388425918841856508 : Int) * (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) = (-14265687615134112667229425719198450859627348417113425971983675164169568458079815851459507005026840882313657380170855410776851837683713016 : Int) * 1 * 148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) = N3.frac (-14265687615134112667229425719198450859627348417113425971983675164169568458079815851459507005026840882313657380170855410776851837683713016) (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15289459162089842595194131645138652612903976270896344213044178201697061820917392659046105831789201483836154390270840563765921444389165964756493074840011460048203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100681044389 : Int) * (1084857119167003595345095264711699399889473606109372162398803634309486144271329272102598857106219601177087853477000055533322560595921 : Int) * (15289459162089842595194131645138652612903976270896344213044178201697061820917392659046105831789201483836154390270840563765921444389165964756493074840011460048203 : Int) = (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * 2098342211163 * 7286446929748272478347033181408981437267723294454426488229334239950473140343963436176636009965111364864899645197988118630402646488252117318202288081 := rfl
  have hBridge32 : ((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) = N3.frac (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269) (15289459162089842595194131645138652612903976270896344213044178201697061820917392659046105831789201483836154390270840563765921444389165964756493074840011460048203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098342211163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100681044389 : Int) * (-100681044389 : Int) * (4403040035148428081812569 : Int) = (10136672699259788383321 : Int) * 2098342211163 * 2098342211163 := rfl
  have hBridge37 : (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) = N3.frac (10136672699259788383321) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082P02LogY ^ 2) = (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogY) := pow_two q11EdgeS000G015082P02LogY
  have hBridge39 : (q11EdgeS000G015082P02LogY ^ 2) = N3.frac (10136672699259788383321) (4403040035148428081812569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403040035148428081812569 - (10136672699259788383321 : Int) * 1) * (4403040035148428081812569 : Int) = (4392903362449168293429248 : Int) * 1 * 4403040035148428081812569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2)) = N3.frac (4392903362449168293429248) (4403040035148428081812569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15289459162089842595194131645138652612903976270896344213044178201697061820917392659046105831789201483836154390270840563765921444389165964756493074840011460048203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403040035148428081812569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15254259790283635756591247869393072925487291592943992807293982317368135605923413604836836845420462483250402313776742137518462219000691082482975572163064261246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4392903362449168293429248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * 4403040035148428081812569 * (15254259790283635756591247869393072925487291592943992807293982317368135605923413604836836845420462483250402313776742137518462219000691082482975572163064261246976 : Int) = (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * 15289459162089842595194131645138652612903976270896344213044178201697061820917392659046105831789201483836154390270840563765921444389165964756493074840011460048203 * (4392903362449168293429248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))) = N3.frac (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269) (15254259790283635756591247869393072925487291592943992807293982317368135605923413604836836845420462483250402313776742137518462219000691082482975572163064261246976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15254259790283635756591247869393072925487291592943992807293982317368135605923413604836836845420462483250402313776742137518462219000691082482975572163064261246976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * (7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 : Int) = (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * 1 * 15254259790283635756591247869393072925487291592943992807293982317368135605923413604836836845420462483250402313776742137518462219000691082482975572163064261246976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2)))) = N3.frac (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269) (7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G015082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G015082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((249707645847 : Int) * 1099511627776 - (998830583387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082P02LogUp - q11EdgeS000G015082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998830583387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998830583387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998830583387 : Int) = (1 : Int) * 1099511627776 * (998830583387 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082P02LogUp - q11EdgeS000G015082P02LogDown) / q11EdgeS000G015082P02LogDown) = N3.frac (1) (998830583387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14265687615134112667229425719198450859627348417113425971983675164169568458079815851459507005026840882313657380170855410776851837683713016 : Int) * 7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 - (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * 148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555) * (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 : Int) = (-40286434559253498978563792901440423973606369353401890065893355408450121110938963300830278830378750605787894744706918814757365627082684564580192492881828647423203 : Int) * 148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 * 7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) = N3.frac (-40286434559253498978563792901440423973606369353401890065893355408450121110938963300830278830378750605787894744706918814757365627082684564580192492881828647423203) (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (40005888388900755243898326531248999161806156044574718685205890057337162891663920796681691479593536213816267359624901655364771940471554257229025672386576384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40286434559253498978563792901440423973606369353401890065893355408450121110938963300830278830378750605787894744706918814757365627082684564580192492881828647423203 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840) * (40005888388900755243898326531248999161806156044574718685205890057337162891663920796681691479593536213816267359624901655364771940471554257229025672386576384000000000000000000000 : Int) = (51617923691250702084338150749039279533915120989569434768645336373256498041600593744359167550705892532494043510643212108416328710818299845291344074110927758724893095195387594381 : Int) * 419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogK : Rat) * L2.lo)) = N3.frac (51617923691250702084338150749039279533915120989569434768645336373256498041600593744359167550705892532494043510643212108416328710818299845291344074110927758724893095195387594381) (40005888388900755243898326531248999161806156044574718685205890057337162891663920796681691479593536213816267359624901655364771940471554257229025672386576384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14265687615134112667229425719198450859627348417113425971983675164169568458079815851459507005026840882313657380170855410776851837683713016 : Int) * 7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 + (109224547770575751687062130119872312567896753830541600271394865426407897855162160504596814894571963754092258825670570581705913792013064493337269 : Int) * 148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555) * (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 : Int) = (-40286434559253486963863538138107738396772056167447507597250434048874091257503766395961514762541095100138256341790905864608894803319920576929675371444734380323613 : Int) * 148544887431676391357656628187124175629497150199824096525266796954543600572992760356836893485948399202433263783739092969667491980330056555 * 7627129895141817878295623934696536462743645796471996403646991158684067802961706802418418422710231241625201156888371068759231109500345541241487786081532130623488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) = N3.frac (-40286434559253486963863538138107738396772056167447507597250434048874091257503766395961514762541095100138256341790905864608894803319920576929675371444734380323613) (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998830583387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59927449176114283329465616629758500778700074115137114600083501961089104166127696304716144749866102612769437661265772683108244431788429252611689747783466740613120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40286434559253486963863538138107738396772056167447507597250434048874091257503766395961514762541095100138256341790905864608894803319920576929675371444734380323613 : Int) * 998830583387 + (1 : Int) * 419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840) * (59927449176114283329465616629758500778700074115137114600083501961089104166127696304716144749866102612769437661265772683108244431788429252611689747783466740613120 : Int) = (-5755204936976214812029474969222936508896820082842065383694182178232858678709126496414641818069369384170551057051277175677768391063789302128448435255013658419899 : Int) * 419492144232799983306259316408309505450900518805959802200584513727623729162893874133013013249062718289386063628860408781757711022519004768281828234484267184291840 * 998830583387 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogUp - q11EdgeS000G015082P02LogDown) / q11EdgeS000G015082P02LogDown)) = N3.frac (-5755204936976214812029474969222936508896820082842065383694182178232858678709126496414641818069369384170551057051277175677768391063789302128448435255013658419899) (59927449176114283329465616629758500778700074115137114600083501961089104166127696304716144749866102612769437661265772683108244431788429252611689747783466740613120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59927449176114283329465616629758500778700074115137114600083501961089104166127696304716144749866102612769437661265772683108244431788429252611689747783466740613120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5715126912700107891985475218749857023115165149224959812172270008191023270237702970954527354227648030545181051374985950766395991495936322461289381769510912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5755204936976214812029474969222936508896820082842065383694182178232858678709126496414641818069369384170551057051277175677768391063789302128448435255013658419899 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 59927449176114283329465616629758500778700074115137114600083501961089104166127696304716144749866102612769437661265772683108244431788429252611689747783466740613120) * (5715126912700107891985475218749857023115165149224959812172270008191023270237702970954527354227648030545181051374985950766395991495936322461289381769510912000000000000000000000 : Int) = (7373989098755822279563168934462296406112220852360202894355316210170065837166242445730953465852856940492695468548478696271887669694682203742527728853105448359729340122017941557 : Int) * 59927449176114283329465616629758500778700074115137114600083501961089104166127696304716144749866102612769437661265772683108244431788429252611689747783466740613120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogUp - q11EdgeS000G015082P02LogDown) / q11EdgeS000G015082P02LogDown)) + ((q11EdgeS000G015082P02LogK : Rat) * L2.hi)) = N3.frac (7373989098755822279563168934462296406112220852360202894355316210170065837166242445730953465852856940492695468548478696271887669694682203742527728853105448359729340122017941557) (5715126912700107891985475218749857023115165149224959812172270008191023270237702970954527354227648030545181051374985950766395991495936322461289381769510912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (40005888388900755243898326531248999161806156044574718685205890057337162891663920796681691479593536213816267359624901655364771940471554257229025672386576384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418653842866 : Int) * 40005888388900755243898326531248999161806156044574718685205890057337162891663920796681691479593536213816267359624901655364771940471554257229025672386576384000000000000000000000 ≤ (51617923691250702084338150749039279533915120989569434768645336373256498041600593744359167550705892532494043510643212108416328710818299845291344074110927758724893095195387594381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067969807414133550975412884581071449894086411252889931045260396790917131293253154575346812865220415537780399512111980054204687355161080411631310308116725863538665090141126656 rfl
  have hInt115 : (51617923691250702084338150749039279533915120989569434768645336373256498041600593744359167550705892532494043510643212108416328710818299845291344074110927758724893095195387594381 : Int) * 1099511627776 < ((1418653842866 : Int)+1) * 40005888388900755243898326531248999161806156044574718685205890057337162891663920796681691479593536213816267359624901655364771940471554257229025672386576384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37937918581486621692922913646667927711912069633321828754160629660546245760370667642106344666728315798278486960112789675310567253116393176817394362078459658136461334909858873343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogK : Rat) * L2.lo))) = N3.frac (1418653842866) 1099511627776 := root129_rdn_cert (1418653842866 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5715126912700107891985475218749857023115165149224959812172270008191023270237702970954527354227648030545181051374985950766395991495936322461289381769510912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418653842868 : Int)-1) * 5715126912700107891985475218749857023115165149224959812172270008191023270237702970954527354227648030545181051374985950766395991495936322461289381769510912000000000000000000000 < (7373989098755822279563168934462296406112220852360202894355316210170065837166242445730953465852856940492695468548478696271887669694682203742527728853105448359729340122017941557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871682869157843720832867334304818651636111642410918228363685076004642327560873201660529469157466460201650013478177230648738893929673053035025354690451260346293379213905887231 rfl
  have hInt119 : (7373989098755822279563168934462296406112220852360202894355316210170065837166242445730953465852856940492695468548478696271887669694682203742527728853105448359729340122017941557 : Int) * 1099511627776 ≤ (1418653842868 : Int) * 5715126912700107891985475218749857023115165149224959812172270008191023270237702970954527354227648030545181051374985950766395991495936322461289381769510912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4843444043542264171152607884445038371479053506814041583808584932186380942676829769293997885070181570343531037896808720117657097566263269426264027079059651653706620786094112768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogUp - q11EdgeS000G015082P02LogDown) / q11EdgeS000G015082P02LogDown)) + ((q11EdgeS000G015082P02LogK : Rat) * L2.hi))) = N3.frac (1418653842868) 1099511627776 := root129_rup_cert (1418653842868 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082P02LogPositive.lo = N3.frac (709326921433) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G015082P02LogPositive.hi = N3.frac (354663460717) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418653842866 : Int) * 549755813888 = (709326921433 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogK : Rat) * L2.lo))) = q11EdgeS000G015082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418653842868 : Int) * 274877906944 = (354663460717 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082P02LogY * q11EdgeS000G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P02LogY) * q11EdgeS000G015082P02LogP6) / ((1 : Rat) - (q11EdgeS000G015082P02LogY ^ 2))))) + ((q11EdgeS000G015082P02LogUp - q11EdgeS000G015082P02LogDown) / q11EdgeS000G015082P02LogDown)) + ((q11EdgeS000G015082P02LogK : Rat) * L2.hi))) = q11EdgeS000G015082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082P02LogValue : QI := ⟨((709326921433 : Rat) / 549755813888), ((354663460717 : Rat) / 274877906944)⟩
theorem q11EdgeS000G015082P02LogValue_exact : logI q11EdgeS000G015082P02LogArgument = q11EdgeS000G015082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P02LogArgument q11EdgeS000G015082P02LogK q11EdgeS000G015082P02LogPositive q11EdgeS000G015082P02LogValue q11EdgeS000G015082P02LogK_exact q11EdgeS000G015082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02LogArgument = N3.frac (90868794829186814086497023201493491432107241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (90868794829186814086497023201493491432107241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90868794829186814086497023201493491432107240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P02LogPositive.lo = N3.frac (709326921433) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082P02LogPositive.hi = N3.frac (354663460717) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G015082P02LogValue.lo = N3.frac (709326921433) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082P02LogValue.hi = N3.frac (354663460717) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (709326921433 : Int) * 549755813888 = (709326921433 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082P02LogPositive.lo = q11EdgeS000G015082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354663460717 : Int) * 274877906944 = (354663460717 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G015082P02LogPositive.hi = q11EdgeS000G015082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P02AtanMagnitude : Rat := ((9531540483488305990829 : Rat) / 136128030950000000000)
def q11EdgeS000G015082P02AtanReduced : Rat := ((136128030950000000000 : Rat) / 9531540483488305990829)
def q11EdgeS000G015082P02AtanRatio : Rat := ((136128030950000000000 : Rat) / 9531540483488305990829)
def q11EdgeS000G015082P02AtanDown : Rat := ((15703060083 : Rat) / 1099511627776)
def q11EdgeS000G015082P02AtanUp : Rat := ((3925765021 : Rat) / 274877906944)
def q11EdgeS000G015082P02AtanIndex : Nat := 0
theorem q11EdgeS000G015082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P02AtanArgument = q11EdgeS000G015082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P02AtanArgument = N3.frac (9531540483488305990829) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (9531540483488305990829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531540483488305990829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P02AtanMagnitude = N3.frac (9531540483488305990829) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531540483488305990829 : Int) * 136128030950000000000 = (9531540483488305990829 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P02AtanArgument = q11EdgeS000G015082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P02AtanMagnitude = q11EdgeS000G015082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P02AtanMagnitude = N3.frac (9531540483488305990829) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (9531540483488305990829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9395412452538305990828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (9531540483488305990829 : Int) = (136128030950000000000 : Int) * 1 * (9531540483488305990829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P02AtanMagnitude) = N3.frac (136128030950000000000) (9531540483488305990829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P02AtanReduced = N3.frac (136128030950000000000) (9531540483488305990829) := rfl
  have hInt14 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 9531540483488305990829 = (136128030950000000000 : Int) * 9531540483488305990829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P02AtanMagnitude) = q11EdgeS000G015082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P02AtanIndex_exact : atIdx q11EdgeS000G015082P02AtanReduced = q11EdgeS000G015082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P02AtanReduced = N3.frac (136128030950000000000) (9531540483488305990829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531540483488305990829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531540483488305990828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 9531540483488305990829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8442516235888305990828 rfl
  have hBridge13 : q11EdgeS000G015082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P02AtanIndex]
theorem q11EdgeS000G015082P02AtanRatio_exact : (q11EdgeS000G015082P02AtanReduced - (q11EdgeS000G015082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P02AtanReduced * ((q11EdgeS000G015082P02AtanIndex : Rat) / 4)) = q11EdgeS000G015082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P02AtanReduced = N3.frac (136128030950000000000) (9531540483488305990829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 9531540483488305990829) * (9531540483488305990829 : Int) = (136128030950000000000 : Int) * 9531540483488305990829 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P02AtanReduced - ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (9531540483488305990829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531540483488305990829 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P02AtanReduced * ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P02AtanReduced * ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (9531540483488305990829 : Int) = (136128030950000000000 : Int) * 9531540483488305990829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P02AtanReduced - ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P02AtanReduced * ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (9531540483488305990829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P02AtanRatio = N3.frac (136128030950000000000) (9531540483488305990829) := rfl
  have hInt35 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531540483488305990829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 9531540483488305990829 = (136128030950000000000 : Int) * 9531540483488305990829 := rfl
  have hBridge38 : ((q11EdgeS000G015082P02AtanReduced - ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P02AtanReduced * ((q11EdgeS000G015082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P02AtanDown_exact : rdn q11EdgeS000G015082P02AtanRatio = q11EdgeS000G015082P02AtanDown := by
  have hBridge1 : q11EdgeS000G015082P02AtanRatio = N3.frac (136128030950000000000) (9531540483488305990829) := rfl
  have hInt2 : 0 < (9531540483488305990829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15703060083 : Int) * 9531540483488305990829 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12469265323366021193 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((15703060083 : Int)+1) * 9531540483488305990829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9519071218164939969635 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P02AtanRatio) = N3.frac (15703060083) 1099511627776 := root129_rdn_cert (15703060083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15703060083 : Int) * 1099511627776 = (15703060083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P02AtanRatio) = q11EdgeS000G015082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P02AtanUp_exact : rup q11EdgeS000G015082P02AtanRatio = q11EdgeS000G015082P02AtanUp := by
  have hBridge1 : q11EdgeS000G015082P02AtanRatio = N3.frac (136128030950000000000) (9531540483488305990829) := rfl
  have hInt2 : 0 < (9531540483488305990829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15703060084 : Int)-1) * 9531540483488305990829 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12469265323366021192 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (15703060084 : Int) * 9531540483488305990829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9519071218164939969636 rfl
  have hBridge5 : (rup q11EdgeS000G015082P02AtanRatio) = N3.frac (15703060084) 1099511627776 := root129_rup_cert (15703060084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P02AtanUp = N3.frac (3925765021) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15703060084 : Int) * 274877906944 = (3925765021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P02AtanRatio) = q11EdgeS000G015082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P02AtanH0 : Rat := ((994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G015082P02AtanH1 : Rat := ((822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G015082P02AtanH2 : Rat := ((136027405902870551312768242103211445491188316917585354606144344153990456757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G015082P02AtanH3 : Rat := ((16073967988388452440844332082939681167554365996791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G015082P02AtanH4 : Rat := ((13295964740897188150065935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G015082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P02AtanP1 : Rat := ((246586095970307966889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082P02AtanP2 : Rat := ((60804702725877930946593167518264720338321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082P02AtanP3 : Rat := ((14993594261809381918036714196392490180159688811267417745853369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082P02AtanP4 : Rat := ((3697211873582387086067121567675410631210984745364269518499494052572076784701099041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082P02AtanP5 : Rat := ((911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082P02AtanP6 : Rat := ((224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082P02AtanH6_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 6 0 = q11EdgeS000G015082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P02AtanH5_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 5 1 = q11EdgeS000G015082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-246586095970307966889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH6)) = q11EdgeS000G015082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P02AtanDown ^ 2) 5 0 q11EdgeS000G015082P02AtanH6 q11EdgeS000G015082P02AtanH5 q11EdgeS000G015082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98cfebc160a2f93e : q11EdgeS000G015082P02AtanH4 = N3.frac (13295964740897188150065935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanH4_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 4 2 = q11EdgeS000G015082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH4 = N3.frac (13295964740897188150065935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98cfebc160a2f93e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-246586095970307966889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-246586095970307966889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH5) = N3.frac (-246586095970307966889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-246586095970307966889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295964740897188150065935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH5)) = N3.frac (13295964740897188150065935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295964740897188150065935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295964740897188150065935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH5)) = q11EdgeS000G015082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P02AtanDown ^ 2) 4 1 q11EdgeS000G015082P02AtanH5 q11EdgeS000G015082P02AtanH4 q11EdgeS000G015082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67b5d38d33fa9fd5 : q11EdgeS000G015082P02AtanH3 = N3.frac (16073967988388452440844332082939681167554365996791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanH3_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 3 3 = q11EdgeS000G015082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH3 = N3.frac (16073967988388452440844332082939681167554365996791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67b5d38d33fa9fd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P02AtanH4 = N3.frac (13295964740897188150065935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98cfebc160a2f93e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-246586095970307966889 : Int) * (13295964740897188150065935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-364288893068522770885868134204578380127425135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH4) = N3.frac (-364288893068522770885868134204578380127425135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-364288893068522770885868134204578380127425135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073967988388452440844332082939681167554365996791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH4)) = N3.frac (16073967988388452440844332082939681167554365996791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073967988388452440844332082939681167554365996791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073967988388452440844332082939681167554365996791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH4)) = q11EdgeS000G015082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P02AtanDown ^ 2) 3 2 q11EdgeS000G015082P02AtanH4 q11EdgeS000G015082P02AtanH3 q11EdgeS000G015082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf82de7e0a4e9f9e : q11EdgeS000G015082P02AtanH2 = N3.frac (136027405902870551312768242103211445491188316917585354606144344153990456757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanH2_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 2 4 = q11EdgeS000G015082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH2 = N3.frac (136027405902870551312768242103211445491188316917585354606144344153990456757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf82de7e0a4e9f9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P02AtanH3 = N3.frac (16073967988388452440844332082939681167554365996791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67b5d38d33fa9fd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-246586095970307966889 : Int) * (16073967988388452440844332082939681167554365996791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-3963617013008413029133090798656045505588628367461033843866669108253199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH3) = N3.frac (-3963617013008413029133090798656045505588628367461033843866669108253199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-3963617013008413029133090798656045505588628367461033843866669108253199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136027405902870551312768242103211445491188316917585354606144344153990456757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH3)) = N3.frac (136027405902870551312768242103211445491188316917585354606144344153990456757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136027405902870551312768242103211445491188316917585354606144344153990456757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136027405902870551312768242103211445491188316917585354606144344153990456757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH3)) = q11EdgeS000G015082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P02AtanDown ^ 2) 2 3 q11EdgeS000G015082P02AtanH3 q11EdgeS000G015082P02AtanH2 q11EdgeS000G015082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6276d2cf66d74e1e : q11EdgeS000G015082P02AtanH1 = N3.frac (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanH1_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 1 5 = q11EdgeS000G015082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH1 = N3.frac (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6276d2cf66d74e1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P02AtanH2 = N3.frac (136027405902870551312768242103211445491188316917585354606144344153990456757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf82de7e0a4e9f9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-246586095970307966889 : Int) * (136027405902870551312768242103211445491188316917585354606144344153990456757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-33542466966557274201511726513488200244591110950559591174451445630278615322299786747193142318973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH2) = N3.frac (-33542466966557274201511726513488200244591110950559591174451445630278615322299786747193142318973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-33542466966557274201511726513488200244591110950559591174451445630278615322299786747193142318973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH2)) = N3.frac (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH2)) = q11EdgeS000G015082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P02AtanDown ^ 2) 1 4 q11EdgeS000G015082P02AtanH2 q11EdgeS000G015082P02AtanH1 q11EdgeS000G015082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d20b09c768089b80 : q11EdgeS000G015082P02AtanH0 = N3.frac (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanH0_exact : hsum (-q11EdgeS000G015082P02AtanDown ^ 2) 0 6 = q11EdgeS000G015082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge8 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (-246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P02AtanH0 = N3.frac (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d20b09c768089b80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P02AtanH1 = N3.frac (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6276d2cf66d74e1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-246586095970307966889 : Int) * (822254381428650709899478821695737099521307467774459637656087664674663758579579712398598824043624841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-67585499270323825594232238238080976852629862055870682325339475608154942990195428412878896247368443239100588104188629883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH1) = N3.frac (-67585499270323825594232238238080976852629862055870682325339475608154942990195428412878896247368443239100588104188629883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-67585499270323825594232238238080976852629862055870682325339475608154942990195428412878896247368443239100588104188629883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH1)) = N3.frac (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P02AtanDown ^ 2)) * q11EdgeS000G015082P02AtanH1)) = q11EdgeS000G015082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P02AtanDown ^ 2) 0 5 q11EdgeS000G015082P02AtanH1 q11EdgeS000G015082P02AtanH0 q11EdgeS000G015082P02AtanH1_exact hBridge33
theorem q11EdgeS000G015082P02AtanP0_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f21cb8dd9b86ee8 : q11EdgeS000G015082P02AtanP1 = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanP1_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP1 = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f21cb8dd9b86ee8
  have hBridge2 : q11EdgeS000G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge10 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (246586095970307966889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02AtanP0 * (q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246586095970307966889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (246586095970307966889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P02AtanP0 * (q11EdgeS000G015082P02AtanDown ^ 2)) = q11EdgeS000G015082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02AtanDown ^ 2) 0 q11EdgeS000G015082P02AtanP0 q11EdgeS000G015082P02AtanP1 q11EdgeS000G015082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7217e3620894731 : q11EdgeS000G015082P02AtanP2 = N3.frac (60804702725877930946593167518264720338321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanP2_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP2 = N3.frac (60804702725877930946593167518264720338321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7217e3620894731
  have hBridge2 : q11EdgeS000G015082P02AtanP1 = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f21cb8dd9b86ee8
  have hBridge3 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge10 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246586095970307966889 : Int) * (246586095970307966889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60804702725877930946593167518264720338321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02AtanP1 * (q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (60804702725877930946593167518264720338321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60804702725877930946593167518264720338321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60804702725877930946593167518264720338321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P02AtanP1 * (q11EdgeS000G015082P02AtanDown ^ 2)) = q11EdgeS000G015082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02AtanDown ^ 2) 1 q11EdgeS000G015082P02AtanP1 q11EdgeS000G015082P02AtanP2 q11EdgeS000G015082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ec116b2e28f901d0 : q11EdgeS000G015082P02AtanP3 = N3.frac (14993594261809381918036714196392490180159688811267417745853369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanP3_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP3 = N3.frac (14993594261809381918036714196392490180159688811267417745853369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec116b2e28f901d0
  have hBridge2 : q11EdgeS000G015082P02AtanP2 = N3.frac (60804702725877930946593167518264720338321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7217e3620894731
  have hBridge3 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge10 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60804702725877930946593167518264720338321 : Int) * (246586095970307966889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14993594261809381918036714196392490180159688811267417745853369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02AtanP2 * (q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (14993594261809381918036714196392490180159688811267417745853369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14993594261809381918036714196392490180159688811267417745853369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14993594261809381918036714196392490180159688811267417745853369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P02AtanP2 * (q11EdgeS000G015082P02AtanDown ^ 2)) = q11EdgeS000G015082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02AtanDown ^ 2) 2 q11EdgeS000G015082P02AtanP2 q11EdgeS000G015082P02AtanP3 q11EdgeS000G015082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_adae3f9ab9200793 : q11EdgeS000G015082P02AtanP4 = N3.frac (3697211873582387086067121567675410631210984745364269518499494052572076784701099041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanP4_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP4 = N3.frac (3697211873582387086067121567675410631210984745364269518499494052572076784701099041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_adae3f9ab9200793
  have hBridge2 : q11EdgeS000G015082P02AtanP3 = N3.frac (14993594261809381918036714196392490180159688811267417745853369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec116b2e28f901d0
  have hBridge3 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge10 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14993594261809381918036714196392490180159688811267417745853369 : Int) * (246586095970307966889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3697211873582387086067121567675410631210984745364269518499494052572076784701099041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02AtanP3 * (q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (3697211873582387086067121567675410631210984745364269518499494052572076784701099041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3697211873582387086067121567675410631210984745364269518499494052572076784701099041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3697211873582387086067121567675410631210984745364269518499494052572076784701099041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P02AtanP3 * (q11EdgeS000G015082P02AtanDown ^ 2)) = q11EdgeS000G015082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02AtanDown ^ 2) 3 q11EdgeS000G015082P02AtanP3 q11EdgeS000G015082P02AtanP4 q11EdgeS000G015082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65bcb0b8ba98156c : q11EdgeS000G015082P02AtanP5 = N3.frac (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanP5_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP5 = N3.frac (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65bcb0b8ba98156c
  have hBridge2 : q11EdgeS000G015082P02AtanP4 = N3.frac (3697211873582387086067121567675410631210984745364269518499494052572076784701099041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_adae3f9ab9200793
  have hBridge3 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge10 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3697211873582387086067121567675410631210984745364269518499494052572076784701099041 : Int) * (246586095970307966889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02AtanP4 * (q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P02AtanP4 * (q11EdgeS000G015082P02AtanDown ^ 2)) = q11EdgeS000G015082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02AtanDown ^ 2) 4 q11EdgeS000G015082P02AtanP4 q11EdgeS000G015082P02AtanP5 q11EdgeS000G015082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e52cef6f54c9156 : q11EdgeS000G015082P02AtanP6 = N3.frac (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanP6_exact : (q11EdgeS000G015082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P02AtanP6 = N3.frac (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e52cef6f54c9156
  have hBridge2 : q11EdgeS000G015082P02AtanP5 = N3.frac (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65bcb0b8ba98156c
  have hBridge3 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15703060083 : Int) * (15703060083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246586095970307966889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P02AtanDown ^ 2) = (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanDown) := pow_two q11EdgeS000G015082P02AtanDown
  have hBridge10 : (q11EdgeS000G015082P02AtanDown ^ 2) = N3.frac (246586095970307966889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (911681041881748628545316917784555522391331960912491349372318222099352168505958860824154485036537653449 : Int) * (246586095970307966889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P02AtanP5 * (q11EdgeS000G015082P02AtanDown ^ 2)) = N3.frac (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P02AtanP5 * (q11EdgeS000G015082P02AtanDown ^ 2)) = q11EdgeS000G015082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P02AtanDown ^ 2) 5 q11EdgeS000G015082P02AtanP5 q11EdgeS000G015082P02AtanP6 q11EdgeS000G015082P02AtanP5_exact hBridge19
def q11EdgeS000G015082P02AtanSeries : QI := ⟨((245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Rat) / (5005 * 2 ^ 520)), ((245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G015082P02AtanShifted : QI := ⟨((245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Rat) / (5005 * 2 ^ 520)), ((245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G015082P02AtanPositive : QI := ⟨((510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G015082P02AtanValue : QI := ⟨((1711406833621 : Rat) / 1099511627776), ((1711406833623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_527f62b21f281802 : q11EdgeS000G015082P02AtanSeries.lo = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5876f4fd84b3d414 : q11EdgeS000G015082P02AtanSeries.hi = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanSeries_exact : atser q11EdgeS000G015082P02AtanRatio = q11EdgeS000G015082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P02AtanRatio q11EdgeS000G015082P02AtanDown q11EdgeS000G015082P02AtanUp q11EdgeS000G015082P02AtanH0 q11EdgeS000G015082P02AtanP6 q11EdgeS000G015082P02AtanSeries
    q11EdgeS000G015082P02AtanDown_exact q11EdgeS000G015082P02AtanUp_exact q11EdgeS000G015082P02AtanH0_exact q11EdgeS000G015082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02AtanDown = N3.frac (15703060083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P02AtanUp = N3.frac (3925765021) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G015082P02AtanH0 = N3.frac (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d20b09c768089b80
  have hBridge7 : q11EdgeS000G015082P02AtanP6 = N3.frac (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e52cef6f54c9156
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15703060083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15703060083 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15703060083 : Int) * (994098617564189483191934648982921490640084100377195181757478512792541179533493664504000582116605696659583620621403596319877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (15610390320037706563759668413988331008393162756396098902155790620962758256466140924606165534844034566665513992380578468803306218169791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanH0) = N3.frac (15610390320037706563759668413988331008393162756396098902155790620962758256466140924606165534844034566665513992380578468803306218169791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15703060083 : Int) * (224807868887763224284119999813900125674871645146174508992685749938076233643615931708307015069655601602705815052994048650161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) = N3.frac (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) / (13 : Rat)) = N3.frac (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15610390320037706563759668413988331008393162756396098902155790620962758256466140924606165534844034566665513992380578468803306218169791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanH0) - ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) / (13 : Rat))) = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15610390320037706563759668413988331008393162756396098902155790620962758256466140924606165534844034566665513992380578468803306218169791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3530171472275732294411341019859622492033760367043433632315168138815524626340046984991569887849188342084800509150651374994903230623363 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (245333450858026151890372891225309490155125862395057217847803922184556481251118592622641475648267534063425467168761498340139882815488624706988428115807546274563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanH0) + ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) / (13 : Rat))) = N3.frac (245333450858026151890372891225309490155125862395057217847803922184556481251118592622641475648267534063425467168761498340139882815488624706988428115807546274563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3925765021 : Int) * 1099511627776 - (15703060083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082P02AtanUp - q11EdgeS000G015082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((245333450858026151890372891225309490155125862395057217847803922184556481251118592622641475648267534063425467168761498340139882815488624706988428115807546274563 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanH0) + ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P02AtanUp - q11EdgeS000G015082P02AtanDown)) = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P02AtanSeries.lo = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_527f62b21f281802
  have hBridge52 : q11EdgeS000G015082P02AtanSeries.hi = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5876f4fd84b3d414
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanH0) - ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) / (13 : Rat))) = q11EdgeS000G015082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanH0) + ((q11EdgeS000G015082P02AtanDown * q11EdgeS000G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P02AtanUp - q11EdgeS000G015082P02AtanDown)) = q11EdgeS000G015082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04c282b87a84757a : q11EdgeS000G015082P02AtanShifted.lo = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7532f588cdbbce80 : q11EdgeS000G015082P02AtanShifted.hi = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanShifted_exact : atanS q11EdgeS000G015082P02AtanReduced = q11EdgeS000G015082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P02AtanReduced q11EdgeS000G015082P02AtanRatio q11EdgeS000G015082P02AtanIndex q11EdgeS000G015082P02AtanSeries q11EdgeS000G015082P02AtanShifted
    q11EdgeS000G015082P02AtanIndex_exact q11EdgeS000G015082P02AtanRatio_exact q11EdgeS000G015082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02AtanSeries.lo = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_527f62b21f281802
  have hBridge5 : q11EdgeS000G015082P02AtanSeries.hi = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5876f4fd84b3d414
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P02AtanSeries.lo) = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P02AtanSeries.hi) = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P02AtanShifted.lo = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04c282b87a84757a
  have hBridge17 : q11EdgeS000G015082P02AtanShifted.hi = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7532f588cdbbce80
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P02AtanSeries.lo) = q11EdgeS000G015082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P02AtanSeries.hi) = q11EdgeS000G015082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7456c5225899d13d : q11EdgeS000G015082P02AtanPositive.lo = N3.frac (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2cc938d3b4d3d40a : q11EdgeS000G015082P02AtanPositive.hi = N3.frac (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P02AtanPositive_exact : atanP q11EdgeS000G015082P02AtanMagnitude = q11EdgeS000G015082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P02AtanMagnitude q11EdgeS000G015082P02AtanReduced q11EdgeS000G015082P02AtanShifted q11EdgeS000G015082P02AtanPositive
    q11EdgeS000G015082P02AtanReduced_exact q11EdgeS000G015082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02AtanMagnitude = N3.frac (9531540483488305990829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (9531540483488305990829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9395412452538305990828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P02AtanShifted.lo = N3.frac (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04c282b87a84757a
  have hBridge24 : q11EdgeS000G015082P02AtanShifted.hi = N3.frac (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7532f588cdbbce80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (245333450873650503384704432343374384290240659755328951551842102794606561834043578175434402576969666109258244484416432130402522963080341825263265983765528605443 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P02AtanShifted.hi) = N3.frac (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (245333450858026151890370172993275837841259165662471925938485056189073857807221709943174587694305252227247023659947854465116477519096578705429682040319966285053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P02AtanShifted.lo) = N3.frac (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P02AtanPositive.lo = N3.frac (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7456c5225899d13d
  have hBridge46 : q11EdgeS000G015082P02AtanPositive.hi = N3.frac (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cc938d3b4d3d40a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P02AtanShifted.hi) = q11EdgeS000G015082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P02AtanShifted.lo) = q11EdgeS000G015082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P02AtanValue_exact : atanI q11EdgeS000G015082P02AtanArgument = q11EdgeS000G015082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P02AtanArgument q11EdgeS000G015082P02AtanMagnitude q11EdgeS000G015082P02AtanPositive q11EdgeS000G015082P02AtanValue
    q11EdgeS000G015082P02AtanMagnitude_exact q11EdgeS000G015082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02AtanArgument = N3.frac (9531540483488305990829) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (9531540483488305990829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531540483488305990829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P02AtanPositive.lo = N3.frac (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7456c5225899d13d
  have hBridge10 : q11EdgeS000G015082P02AtanPositive.hi = N3.frac (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cc938d3b4d3d40a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1711406833621 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 232418325034856966158520489255151385315214243953551154041176726128591457487932283592567009764717649944604955643648288369631585443674845877343627753685415928901416527748661248 rfl
  have hInt13 : (510017813078051854786281618813907858668688039748333565732470223076246479869752216333343307238601777394065035066849391034591213632438060633995528865832417126238084224977593673 : Int) * 1099511627776 < ((1711406833621 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95248074815546835029799799397291289821671624855359631386100739817831535532175639351248326477105356186198801437520474738391061936568281967294557858011121671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P02AtanPositive.lo) = N3.frac (1711406833621) 1099511627776 := root129_rdn_cert (1711406833621 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1711406833623 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 232418326836279054951074701105792711654028481227096664810847893228286341811805480957709825813514492274558363644407465628685072413616710102972838850773180607319828135344603135 rfl
  have hInt17 : (510017813078349865642532954722272780248195724987007023035411370991105790267126752700098200044939660108035119225331847771812730538037076200936276562104161221584436468954045111 : Int) * 1099511627776 ≤ (1711406833623 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95248073014124746237245587546649963482857387581814120616429572718136651208302441986105510428308513856245393436761297479337574966626417741665346760923356992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G015082P02AtanPositive.hi) = N3.frac (1711406833623) 1099511627776 := root129_rup_cert (1711406833623 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P02AtanValue.lo = N3.frac (1711406833621) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P02AtanValue.hi = N3.frac (1711406833623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711406833621 : Int) * 1099511627776 = (1711406833621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P02AtanPositive.lo) = q11EdgeS000G015082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711406833623 : Int) * 1099511627776 = (1711406833623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P02AtanPositive.hi) = q11EdgeS000G015082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P02 : EV := ⟨⟨((-697119641211 : Rat) / 1099511627776), ((-87139955151 : Rat) / 137438953472)⟩, ⟨((709326921433 : Rat) / 1099511627776), ((354663460717 : Rat) / 549755813888)⟩, ⟨((1711406833621 : Rat) / 1099511627776), ((1711406833623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P02AtU_exact : edge q11EdgeS000G015082P02U q11EdgeS000G015082Y = q11EdgeS000G015082P02 := by
  refine q11Edge082_exact q11EdgeS000G015082P02U q11EdgeS000G015082Y q11EdgeS000G015082P02LogArgument q11EdgeS000G015082P02AtanArgument q11EdgeS000G015082P02LogValue q11EdgeS000G015082P02AtanValue q11EdgeS000G015082P02
    q11EdgeS000G015082P02LogArgument_exact q11EdgeS000G015082P02AtanArgument_exact q11EdgeS000G015082P02LogValue_exact q11EdgeS000G015082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P02U = N3.frac (9531540483488305990829) (5000706731023829605000) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (5000706731023829605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000706731023829604999 rfl
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (9531540483488305990829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531540483488305990829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P02LogValue.lo = N3.frac (709326921433) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082P02LogValue.hi = N3.frac (354663460717) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (709326921433 : Int) * (1099511627776 : Int) = (709326921433 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) = N3.frac (709326921433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (354663460717 : Int) * (549755813888 : Int) = (354663460717 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) = N3.frac (354663460717) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P02AtanValue.lo = N3.frac (1711406833621) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P02AtanValue.hi = N3.frac (1711406833623) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((709326921433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390184706343 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390184706343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531540483488305990829 : Int) * (-390184706343 : Int) * (5498335197858410688038809108480000 : Int) = (-3719061324546300913306141016128347 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3719061324546300913306141016128347) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1711406833621 : Int) * (8591148746653766700060639232 : Int) = (364016316273751544640546875 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.lo) = N3.frac (364016316273751544640546875) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3719061324546300913306141016128347 : Int) * 8591148746653766700060639232 + (364016316273751544640546875 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (-3486090882131099924736191016128347 : Int) * 5498335197858410688038809108480000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.lo)) = N3.frac (-3486090882131099924736191016128347) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((354663460717 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195092353171 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195092353171) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531540483488305990829 : Int) * (-195092353171 : Int) * (2749167598929205344019404554240000 : Int) = (-1859530662268384686411326355068759 : Int) * 5000706731023829605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1859530662268384686411326355068759) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1711406833623 : Int) * (8591148746653766700060639232 : Int) = (364016316274176944737265625 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.hi) = N3.frac (364016316274176944737265625) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1859530662268384686411326355068759 : Int) * 8591148746653766700060639232 + (364016316274176944737265625 : Int) * 2749167598929205344019404554240000) * (2749167598929205344019404554240000 : Int) = (-1743045441060648064095401355068759 : Int) * 2749167598929205344019404554240000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.hi)) = N3.frac (-1743045441060648064095401355068759) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-697119641211 : Int) * 5498335197858410688038809108480000 ≤ (-3486090882131099924736191016128347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1830524344301783425950098263113728 rfl
  have hInt80 : (-3486090882131099924736191016128347 : Int) * 1099511627776 < ((-697119641211 : Int)+1) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3667810853556627262088710845366271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.lo))) = N3.frac (-697119641211) 1099511627776 := root129_rdn_cert (-697119641211 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749167598929205344019404554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-697119641208 : Int)-1) * 2749167598929205344019404554240000 < (-1743045441060648064095401355068759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806621123294791917922023181910015 rfl
  have hInt84 : (-1743045441060648064095401355068759 : Int) * 1099511627776 ≤ (-697119641208 : Int) * 2749167598929205344019404554240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1942546475634413426097381372329984 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.hi))) = N3.frac (-697119641208) 1099511627776 := root129_rup_cert (-697119641208 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P02.g.lo = N3.frac (-697119641211) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-697119641211 : Int) * 1099511627776 = (-697119641211 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.lo))) = q11EdgeS000G015082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P02.g.hi = N3.frac (-87139955151) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-697119641208 : Int) * 137438953472 = (-87139955151 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P02AtanValue.hi))) = q11EdgeS000G015082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P02.l.lo = N3.frac (709326921433) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (709326921433 : Int) * 1099511627776 = (709326921433 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.lo) = q11EdgeS000G015082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P02.l.hi = N3.frac (354663460717) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (354663460717 : Int) * 549755813888 = (354663460717 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P02LogValue.hi) = q11EdgeS000G015082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P02.a.lo = N3.frac (1711406833621) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711406833621 : Int) * 1099511627776 = (1711406833621 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P02AtanValue.lo = q11EdgeS000G015082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P02.a.hi = N3.frac (1711406833623) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711406833623 : Int) * 1099511627776 = (1711406833623 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P02AtanValue.hi = q11EdgeS000G015082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P02_exact : edge (q11EdgeS000G015082X - pinnedEdge 2) q11EdgeS000G015082Y = q11EdgeS000G015082P02 := by
  rw [q11EdgeS000G015082P02U_exact]
  exact q11EdgeS000G015082P02AtU_exact

end Li2Lean.P0.Q11Data
end
