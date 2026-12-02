/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082F04U : Rat := ((1393531045549731595789 : Rat) / 202816461802779805000)
def q11EdgeS003G014082F04LogArgument : Rat := ((1944882736378919630681030366418720482532521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082F04AtanArgument : Rat := ((1393531045549731595789 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082F04U_exact : q11EdgeS003G014082X + frequencyEdge 4 = q11EdgeS003G014082F04U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 2 + (9 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (1393531045549731595789 : Int) * 202816461802779805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G014082X + frequencyEdge 4) = N3.frac (1393531045549731595789) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082F04U = N3.frac (1393531045549731595789) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1393531045549731595789 : Int) * 202816461802779805000 = (1393531045549731595789 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X + frequencyEdge 4) = q11EdgeS003G014082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082F04LogArgument_exact : q11EdgeS003G014082F04U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082F04LogArgument := by
  have hBridge1 : q11EdgeS003G014082F04U = N3.frac (1393531045549731595789) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1393531045549731595789 : Int) * (1393531045549731595789 : Int) * (41134517178198439669195625315838025000000 : Int) = (1941928774910928115600930366418720482532521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082F04U * q11EdgeS003G014082F04U) = N3.frac (1941928774910928115600930366418720482532521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04U ^ 2) = (q11EdgeS003G014082F04U * q11EdgeS003G014082F04U) := pow_two q11EdgeS003G014082F04U
  have hBridge8 : (q11EdgeS003G014082F04U ^ 2) = N3.frac (1941928774910928115600930366418720482532521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1941928774910928115600930366418720482532521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (1944882736378919630681030366418720482532521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082F04U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (1944882736378919630681030366418720482532521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082F04LogArgument = N3.frac (1944882736378919630681030366418720482532521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1944882736378919630681030366418720482532521 : Int) * 41134517178198439669195625315838025000000 = (1944882736378919630681030366418720482532521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082F04U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082F04AtanArgument_exact : q11EdgeS003G014082F04U / q11EdgeS003G014082Y = q11EdgeS003G014082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G014082F04U = N3.frac (1393531045549731595789) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1393531045549731595789 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (1393531045549731595789 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082F04U / q11EdgeS003G014082Y) = N3.frac (1393531045549731595789) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082F04AtanArgument = N3.frac (1393531045549731595789) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1393531045549731595789 : Int) * 54350358490000000000 = (1393531045549731595789 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082F04U / q11EdgeS003G014082Y) = q11EdgeS003G014082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082F04LogK : Int := 6
def q11EdgeS003G014082F04LogDown : Rat := ((203070518881 : Rat) / 274877906944)
def q11EdgeS003G014082F04LogUp : Rat := ((812282075525 : Rat) / 1099511627776)
def q11EdgeS003G014082F04LogY : Rat := ((-71807388063 : Rat) / 477948425825)
theorem q11EdgeS003G014082F04LogK_exact : logRed q11EdgeS003G014082F04LogArgument = q11EdgeS003G014082F04LogK := by
  have hBridge1 : q11EdgeS003G014082F04LogArgument = N3.frac (1944882736378919630681030366418720482532521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1999282480931635808988657858770993030119 : Int) * 1944882736378919630681030366418720482532521 + (94528154188950011961075741645712799228670 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082F04LogArgument.num = (1944882736378919630681030366418720482532521 : Int) ∧ q11EdgeS003G014082F04LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (-1999282480931635808988657858770993030119) (94528154188950011961075741645712799228670) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1944882736378919630681030366418720482532521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1944882736378919630681030366418720482532521 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1944882736378919630681030366418720482532521 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2632609099404700138828520020213633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1944882736378919630681030366418720482532521 : Int) * 1 * (2632609099404700138828520020213633600000000 : Int) = (1944882736378919630681030366418720482532521 : Int) * 41134517178198439669195625315838025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082F04LogArgument / pow2z (6 : Int)) = N3.frac (1944882736378919630681030366418720482532521) (2632609099404700138828520020213633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2632609099404700138828520020213633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632609099404700138828520020213633599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1944882736378919630681030366418720482532521 : Int) * 3 ≤ (4 : Int) * 2632609099404700138828520020213633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4695788188482041663270988981598372952402437 rfl
  have hBridge42 : (q11EdgeS003G014082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2632609099404700138828520020213633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632609099404700138828520020213633599999999 rfl
  have hInt45 : (2 : Int) * 2632609099404700138828520020213633600000000 ≤ (1944882736378919630681030366418720482532521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569430010327358614386051058828894247597563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G014082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1944882736378919630681030366418720482532521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS003G014082F04LogDown_exact : rdn (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK) = q11EdgeS003G014082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogArgument = N3.frac (1944882736378919630681030366418720482532521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2632609099404700138828520020213633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1944882736378919630681030366418720482532521 : Int) * 1 * (2632609099404700138828520020213633600000000 : Int) = (1944882736378919630681030366418720482532521 : Int) * 41134517178198439669195625315838025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK) = N3.frac (1944882736378919630681030366418720482532521) (2632609099404700138828520020213633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2632609099404700138828520020213633600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (812282075524 : Int) * 2632609099404700138828520020213633600000000 ≤ (1944882736378919630681030366418720482532521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1608753453899265681616350858820333166903296 rfl
  have hInt18 : (1944882736378919630681030366418720482532521 : Int) * 1099511627776 < ((812282075524 : Int)+1) * 2632609099404700138828520020213633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023855645505434457212169161393300433096703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK)) = N3.frac (812282075524) 1099511627776 := root129_rdn_cert (812282075524 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F04LogDown = N3.frac (203070518881) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812282075524 : Int) * 274877906944 = (203070518881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK)) = q11EdgeS003G014082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F04LogUp_exact : rup (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK) = q11EdgeS003G014082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogArgument = N3.frac (1944882736378919630681030366418720482532521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2632609099404700138828520020213633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1944882736378919630681030366418720482532521 : Int) * 1 * (2632609099404700138828520020213633600000000 : Int) = (1944882736378919630681030366418720482532521 : Int) * 41134517178198439669195625315838025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK) = N3.frac (1944882736378919630681030366418720482532521) (2632609099404700138828520020213633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2632609099404700138828520020213633600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((812282075525 : Int)-1) * 2632609099404700138828520020213633600000000 < (1944882736378919630681030366418720482532521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608753453899265681616350858820333166903295 rfl
  have hInt18 : (1944882736378919630681030366418720482532521 : Int) * 1099511627776 ≤ (812282075525 : Int) * 2632609099404700138828520020213633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023855645505434457212169161393300433096704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK)) = N3.frac (812282075525) 1099511627776 := root129_rup_cert (812282075525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F04LogUp = N3.frac (812282075525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812282075525 : Int) * 1099511627776 = (812282075525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082F04LogArgument / pow2z q11EdgeS003G014082F04LogK)) = q11EdgeS003G014082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F04LogY_exact : logCoordinate q11EdgeS003G014082F04LogDown = q11EdgeS003G014082F04LogY := by
  have hBridge1 : q11EdgeS003G014082F04LogDown = N3.frac (203070518881) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((203070518881 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-71807388063 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082F04LogDown - (1 : Rat)) = N3.frac (-71807388063) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((203070518881 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (477948425825 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082F04LogDown + (1 : Rat)) = N3.frac (477948425825) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-71807388063 : Int) * 274877906944 * (477948425825 : Int) = (-71807388063 : Int) * 274877906944 * (477948425825 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082F04LogDown - (1 : Rat)) / (q11EdgeS003G014082F04LogDown + (1 : Rat))) = N3.frac (-71807388063) (477948425825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082F04LogDown = ((q11EdgeS003G014082F04LogDown - (1 : Rat)) / (q11EdgeS003G014082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082F04LogDown = N3.frac (-71807388063) (477948425825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt23 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-71807388063 : Int) * 477948425825 = (-71807388063 : Int) * 477948425825 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082F04LogDown = q11EdgeS003G014082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082F04LogH0 : Rat := ((48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068 : Rat) / 47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125)
def q11EdgeS003G014082F04LogH1 : Rat := ((212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941 : Rat) / 629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375)
def q11EdgeS003G014082F04LogH2 : Rat := ((186584881217138929880130349582462056372926006352354693844973828033829088 : Rat) / 917861045295741078173070995958225270414132080650154927264984280517578125)
def q11EdgeS003G014082F04LogH3 : Rat := ((584270035714501196363128053247414605206704908727 : Rat) / 4018045657432898961123145178347837671784342578125)
def q11EdgeS003G014082F04LogH4 : Rat := ((2559188384058423270264596 : Rat) / 22615035077110957166131875)
def q11EdgeS003G014082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F04LogP1 : Rat := ((5156300980430274891969 : Rat) / 228434697748595526930625)
def q11EdgeS003G014082F04LogP2 : Rat := ((26587439800786214094443434141898934620696961 : Rat) / 52182411135492194300300586731790099633562890625)
def q11EdgeS003G014082F04LogP3 : Rat := ((137092841911924868293684071171190089434242598597758358885761606209 : Rat) / 11920273315529104911338584363093834680703014034417596457986808837890625)
def q11EdgeS003G014082F04LogP4 : Rat := ((706891955160430879812470772108306673004272679743850234166832586896978591143865394635521 : Rat) / 2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625)
def q11EdgeS003G014082F04LogP5 : Rat := ((3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849 : Rat) / 622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625)
def q11EdgeS003G014082F04LogP6 : Rat := ((18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681 : Rat) / 142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625)
theorem q11EdgeS003G014082F04LogH6_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 6 0 = q11EdgeS003G014082F04LogH6 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082F04LogH5_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 5 1 = q11EdgeS003G014082F04LogH5 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156300980430274891969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 228434697748595526930625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH6)) = q11EdgeS003G014082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 5 0 q11EdgeS003G014082F04LogH6 q11EdgeS003G014082F04LogH5 q11EdgeS003G014082F04LogH6_exact hBridge32
theorem q11EdgeS003G014082F04LogH4_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 4 2 = q11EdgeS003G014082F04LogH4 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH4 = N3.frac (2559188384058423270264596) (22615035077110957166131875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2512781675234550796236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156300980430274891969 : Int) * (1 : Int) * (2512781675234550796236875 : Int) = (5156300980430274891969 : Int) * 228434697748595526930625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH5) = N3.frac (5156300980430274891969) (2512781675234550796236875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2512781675234550796236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22615035077110957166131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2512781675234550796236875 + (5156300980430274891969 : Int) * 9) * (22615035077110957166131875 : Int) = (2559188384058423270264596 : Int) * 9 * 2512781675234550796236875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH5)) = N3.frac (2559188384058423270264596) (22615035077110957166131875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22615035077110957166131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22615035077110957166131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2559188384058423270264596 : Int) * 22615035077110957166131875 = (2559188384058423270264596 : Int) * 22615035077110957166131875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH5)) = q11EdgeS003G014082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 4 1 q11EdgeS003G014082F04LogH5 q11EdgeS003G014082F04LogH4 q11EdgeS003G014082F04LogH5_exact hBridge32
theorem q11EdgeS003G014082F04LogH3_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 3 3 = q11EdgeS003G014082F04LogH3 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH3 = N3.frac (584270035714501196363128053247414605206704908727) (4018045657432898961123145178347837671784342578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F04LogH4 = N3.frac (2559188384058423270264596) (22615035077110957166131875) := rfl
  have hInt19 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22615035077110957166131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (574006522490414137303306454049691095969191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156300980430274891969 : Int) * (2559188384058423270264596 : Int) * (574006522490414137303306454049691095969191796875 : Int) = (1466216174869579865688799885389072748216158836 : Int) * 228434697748595526930625 * 22615035077110957166131875 := rfl
  have hBridge23 : ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH4) = N3.frac (1466216174869579865688799885389072748216158836) (574006522490414137303306454049691095969191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574006522490414137303306454049691095969191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4018045657432898961123145178347837671784342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 574006522490414137303306454049691095969191796875 + (1466216174869579865688799885389072748216158836 : Int) * 7) * (4018045657432898961123145178347837671784342578125 : Int) = (584270035714501196363128053247414605206704908727 : Int) * 7 * 574006522490414137303306454049691095969191796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH4)) = N3.frac (584270035714501196363128053247414605206704908727) (4018045657432898961123145178347837671784342578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4018045657432898961123145178347837671784342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4018045657432898961123145178347837671784342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (584270035714501196363128053247414605206704908727 : Int) * 4018045657432898961123145178347837671784342578125 = (584270035714501196363128053247414605206704908727 : Int) * 4018045657432898961123145178347837671784342578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH4)) = q11EdgeS003G014082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 3 2 q11EdgeS003G014082F04LogH4 q11EdgeS003G014082F04LogH3 q11EdgeS003G014082F04LogH4_exact hBridge32
theorem q11EdgeS003G014082F04LogH2_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 2 4 = q11EdgeS003G014082F04LogH2 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH2 = N3.frac (186584881217138929880130349582462056372926006352354693844973828033829088) (917861045295741078173070995958225270414132080650154927264984280517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F04LogH3 = N3.frac (584270035714501196363128053247414605206704908727) (4018045657432898961123145178347837671784342578125) := rfl
  have hInt19 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4018045657432898961123145178347837671784342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156300980430274891969 : Int) * (584270035714501196363128053247414605206704908727 : Int) * (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) = (3012672157990714245516150390817002290099590222323708391976971930313463 : Int) * 228434697748595526930625 * 4018045657432898961123145178347837671784342578125 := rfl
  have hBridge23 : ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH3) = N3.frac (3012672157990714245516150390817002290099590222323708391976971930313463) (917861045295741078173070995958225270414132080650154927264984280517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 917861045295741078173070995958225270414132080650154927264984280517578125 + (3012672157990714245516150390817002290099590222323708391976971930313463 : Int) * 5) * (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) = (186584881217138929880130349582462056372926006352354693844973828033829088 : Int) * 5 * 917861045295741078173070995958225270414132080650154927264984280517578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH3)) = N3.frac (186584881217138929880130349582462056372926006352354693844973828033829088) (917861045295741078173070995958225270414132080650154927264984280517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186584881217138929880130349582462056372926006352354693844973828033829088 : Int) * 917861045295741078173070995958225270414132080650154927264984280517578125 = (186584881217138929880130349582462056372926006352354693844973828033829088 : Int) * 917861045295741078173070995958225270414132080650154927264984280517578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH3)) = q11EdgeS003G014082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 2 3 q11EdgeS003G014082F04LogH3 q11EdgeS003G014082F04LogH2 q11EdgeS003G014082F04LogH3_exact hBridge32
theorem q11EdgeS003G014082F04LogH1_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 1 5 = q11EdgeS003G014082F04LogH1 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH1 = N3.frac (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941) (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F04LogH2 = N3.frac (186584881217138929880130349582462056372926006352354693844973828033829088) (917861045295741078173070995958225270414132080650154927264984280517578125) := rfl
  have hInt19 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917861045295741078173070995958225270414132080650154927264984280517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209671310457342561435178339774331656434301042307080538839762540142269040199967069787139892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156300980430274891969 : Int) * (186584881217138929880130349582462056372926006352354693844973828033829088 : Int) * (209671310457342561435178339774331656434301042307080538839762540142269040199967069787139892578125 : Int) = (962087805953399846545820554365229044374765677585035058540128541208100582697794434516609794272 : Int) * 228434697748595526930625 * 917861045295741078173070995958225270414132080650154927264984280517578125 := rfl
  have hBridge23 : ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH2) = N3.frac (962087805953399846545820554365229044374765677585035058540128541208100582697794434516609794272) (209671310457342561435178339774331656434301042307080538839762540142269040199967069787139892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209671310457342561435178339774331656434301042307080538839762540142269040199967069787139892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209671310457342561435178339774331656434301042307080538839762540142269040199967069787139892578125 + (962087805953399846545820554365229044374765677585035058540128541208100582697794434516609794272 : Int) * 3) * (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 : Int) = (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941 : Int) * 3 * 209671310457342561435178339774331656434301042307080538839762540142269040199967069787139892578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH2)) = N3.frac (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941) (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941 : Int) * 629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 = (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941 : Int) * 629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH2)) = q11EdgeS003G014082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 1 4 q11EdgeS003G014082F04LogH2 q11EdgeS003G014082F04LogH1 q11EdgeS003G014082F04LogH2_exact hBridge32
theorem q11EdgeS003G014082F04LogH0_exact : hsum (q11EdgeS003G014082F04LogY ^ 2) 0 6 = q11EdgeS003G014082F04LogH0 := by
  have hBridge1 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt2 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge6 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge8 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F04LogH0 = N3.frac (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068) (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F04LogH1 = N3.frac (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941) (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375) := rfl
  have hInt19 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156300980430274891969 : Int) * (212557573875202760974815801437427343567425339339835644015382925765893341948060453090689721960941 : Int) * (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) = (365336942190196193749831358979233806136225059493862556409123687569625839806782042554081843228601770766207511870860943 : Int) * 228434697748595526930625 * 629013931372027684305535019322994969302903126921241616519287620426807120599901209361419677734375 := rfl
  have hBridge23 : ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH1) = N3.frac (365336942190196193749831358979233806136225059493862556409123687569625839806782042554081843228601770766207511870860943) (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 + (365336942190196193749831358979233806136225059493862556409123687569625839806782042554081843228601770766207511870860943 : Int) * 1) * (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) = (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068 : Int) * 1 * 47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH1)) = N3.frac (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068) (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068 : Int) * 47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 = (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068 : Int) * 47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F04LogY ^ 2) * q11EdgeS003G014082F04LogH1)) = q11EdgeS003G014082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 0 5 q11EdgeS003G014082F04LogH1 q11EdgeS003G014082F04LogH0 q11EdgeS003G014082F04LogH1_exact hBridge32
theorem q11EdgeS003G014082F04LogP0_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F04LogP0 := by
  have hBridge1 : q11EdgeS003G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082F04LogP1_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F04LogP1 := by
  have hBridge1 : q11EdgeS003G014082F04LogP1 = N3.frac (5156300980430274891969) (228434697748595526930625) := rfl
  have hBridge2 : q11EdgeS003G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt4 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge8 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge10 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5156300980430274891969 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 1 * 228434697748595526930625 := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogP0 * (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5156300980430274891969 : Int) * 228434697748595526930625 = (5156300980430274891969 : Int) * 228434697748595526930625 := rfl
  have hBridge19 : (q11EdgeS003G014082F04LogP0 * (q11EdgeS003G014082F04LogY ^ 2)) = q11EdgeS003G014082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 0 q11EdgeS003G014082F04LogP0 q11EdgeS003G014082F04LogP1 q11EdgeS003G014082F04LogP0_exact hBridge19
theorem q11EdgeS003G014082F04LogP2_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F04LogP2 := by
  have hBridge1 : q11EdgeS003G014082F04LogP2 = N3.frac (26587439800786214094443434141898934620696961) (52182411135492194300300586731790099633562890625) := rfl
  have hBridge2 : q11EdgeS003G014082F04LogP1 = N3.frac (5156300980430274891969) (228434697748595526930625) := rfl
  have hBridge3 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt4 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge8 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge10 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge9.trans hBridge8
  have hInt11 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52182411135492194300300586731790099633562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5156300980430274891969 : Int) * (5156300980430274891969 : Int) * (52182411135492194300300586731790099633562890625 : Int) = (26587439800786214094443434141898934620696961 : Int) * 228434697748595526930625 * 228434697748595526930625 := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogP1 * (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (26587439800786214094443434141898934620696961) (52182411135492194300300586731790099633562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52182411135492194300300586731790099633562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52182411135492194300300586731790099633562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26587439800786214094443434141898934620696961 : Int) * 52182411135492194300300586731790099633562890625 = (26587439800786214094443434141898934620696961 : Int) * 52182411135492194300300586731790099633562890625 := rfl
  have hBridge19 : (q11EdgeS003G014082F04LogP1 * (q11EdgeS003G014082F04LogY ^ 2)) = q11EdgeS003G014082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 1 q11EdgeS003G014082F04LogP1 q11EdgeS003G014082F04LogP2 q11EdgeS003G014082F04LogP1_exact hBridge19
theorem q11EdgeS003G014082F04LogP3_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F04LogP3 := by
  have hBridge1 : q11EdgeS003G014082F04LogP3 = N3.frac (137092841911924868293684071171190089434242598597758358885761606209) (11920273315529104911338584363093834680703014034417596457986808837890625) := rfl
  have hBridge2 : q11EdgeS003G014082F04LogP2 = N3.frac (26587439800786214094443434141898934620696961) (52182411135492194300300586731790099633562890625) := rfl
  have hBridge3 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt4 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge8 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge10 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge9.trans hBridge8
  have hInt11 : (52182411135492194300300586731790099633562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11920273315529104911338584363093834680703014034417596457986808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26587439800786214094443434141898934620696961 : Int) * (5156300980430274891969 : Int) * (11920273315529104911338584363093834680703014034417596457986808837890625 : Int) = (137092841911924868293684071171190089434242598597758358885761606209 : Int) * 52182411135492194300300586731790099633562890625 * 228434697748595526930625 := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogP2 * (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (137092841911924868293684071171190089434242598597758358885761606209) (11920273315529104911338584363093834680703014034417596457986808837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11920273315529104911338584363093834680703014034417596457986808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11920273315529104911338584363093834680703014034417596457986808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137092841911924868293684071171190089434242598597758358885761606209 : Int) * 11920273315529104911338584363093834680703014034417596457986808837890625 = (137092841911924868293684071171190089434242598597758358885761606209 : Int) * 11920273315529104911338584363093834680703014034417596457986808837890625 := rfl
  have hBridge19 : (q11EdgeS003G014082F04LogP2 * (q11EdgeS003G014082F04LogY ^ 2)) = q11EdgeS003G014082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 2 q11EdgeS003G014082F04LogP2 q11EdgeS003G014082F04LogP3 q11EdgeS003G014082F04LogP2_exact hBridge19
theorem q11EdgeS003G014082F04LogP4_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F04LogP4 := by
  have hBridge1 : q11EdgeS003G014082F04LogP4 = N3.frac (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521) (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625) := rfl
  have hBridge2 : q11EdgeS003G014082F04LogP3 = N3.frac (137092841911924868293684071171190089434242598597758358885761606209) (11920273315529104911338584363093834680703014034417596457986808837890625) := rfl
  have hBridge3 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt4 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge8 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge10 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge9.trans hBridge8
  have hInt11 : (11920273315529104911338584363093834680703014034417596457986808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137092841911924868293684071171190089434242598597758358885761606209 : Int) * (5156300980430274891969 : Int) * (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 : Int) = (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521 : Int) * 11920273315529104911338584363093834680703014034417596457986808837890625 * 228434697748595526930625 := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogP3 * (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521) (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521 : Int) * 2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 = (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521 : Int) * 2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 := rfl
  have hBridge19 : (q11EdgeS003G014082F04LogP3 * (q11EdgeS003G014082F04LogY ^ 2)) = q11EdgeS003G014082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 3 q11EdgeS003G014082F04LogP3 q11EdgeS003G014082F04LogP4 q11EdgeS003G014082F04LogP3_exact hBridge19
theorem q11EdgeS003G014082F04LogP5_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F04LogP5 := by
  have hBridge1 : q11EdgeS003G014082F04LogP5 = N3.frac (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849) (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625) := rfl
  have hBridge2 : q11EdgeS003G014082F04LogP4 = N3.frac (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521) (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625) := rfl
  have hBridge3 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt4 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge8 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge10 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge9.trans hBridge8
  have hInt11 : (2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (706891955160430879812470772108306673004272679743850234166832586896978591143865394635521 : Int) * (5156300980430274891969 : Int) * (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 : Int) = (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849 : Int) * 2723004031913539758898419997069242291354558991001045958957955066782714807791780127105712890625 * 228434697748595526930625 := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogP4 * (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849) (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849 : Int) * 622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 = (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849 : Int) * 622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 := rfl
  have hBridge19 : (q11EdgeS003G014082F04LogP4 * (q11EdgeS003G014082F04LogY ^ 2)) = q11EdgeS003G014082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 4 q11EdgeS003G014082F04LogP4 q11EdgeS003G014082F04LogP5 q11EdgeS003G014082F04LogP4_exact hBridge19
theorem q11EdgeS003G014082F04LogP6_exact : (q11EdgeS003G014082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F04LogP6 := by
  have hBridge1 : q11EdgeS003G014082F04LogP6 = N3.frac (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681) (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625) := rfl
  have hBridge2 : q11EdgeS003G014082F04LogP5 = N3.frac (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849) (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625) := rfl
  have hBridge3 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hInt4 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge8 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge10 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge9.trans hBridge8
  have hInt11 : (622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3644947681452003662439714847318220848600342434844876347359871645411075112604138723584156177924456350405030849 : Int) * (5156300980430274891969 : Int) * (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 : Int) = (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681 : Int) * 622028602998376423125946335343267087244974403968524608075928628616777402613146985697555521867189395375156402587890625 * 228434697748595526930625 := rfl
  have hBridge15 : (q11EdgeS003G014082F04LogP5 * (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681) (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681 : Int) * 142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 = (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681 : Int) * 142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 := rfl
  have hBridge19 : (q11EdgeS003G014082F04LogP5 * (q11EdgeS003G014082F04LogY ^ 2)) = q11EdgeS003G014082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04LogY ^ 2) 5 q11EdgeS003G014082F04LogP5 q11EdgeS003G014082F04LogP6 q11EdgeS003G014082F04LogP5_exact hBridge19
def q11EdgeS003G014082F04LogPositive : QI := ⟨((2119918540395 : Rat) / 549755813888), ((4239837080881 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082F04LogPositive_exact : logPos q11EdgeS003G014082F04LogArgument q11EdgeS003G014082F04LogK = q11EdgeS003G014082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082F04LogArgument q11EdgeS003G014082F04LogK q11EdgeS003G014082F04LogDown q11EdgeS003G014082F04LogUp q11EdgeS003G014082F04LogY q11EdgeS003G014082F04LogH0 q11EdgeS003G014082F04LogP6 q11EdgeS003G014082F04LogPositive
    q11EdgeS003G014082F04LogDown_exact q11EdgeS003G014082F04LogUp_exact q11EdgeS003G014082F04LogY_exact q11EdgeS003G014082F04LogH0_exact q11EdgeS003G014082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04LogDown = N3.frac (203070518881) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G014082F04LogUp = N3.frac (812282075525) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082F04LogY = N3.frac (-71807388063) (477948425825) := rfl
  have hBridge7 : q11EdgeS003G014082F04LogH0 = N3.frac (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068) (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125) := rfl
  have hBridge8 : q11EdgeS003G014082F04LogP6 = N3.frac (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681) (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (203070518881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203070518880 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (477948425825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477948425824 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-71807388063 : Int) * 1 < (0 : Int) * 477948425825 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71807388062 rfl
  have hBridge16 : q11EdgeS003G014082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082F04LogY) = N3.frac (71807388063) (477948425825) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-71807388063) (477948425825))
  have hInt18 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-71807388063 : Int) * (48261539373065180774447699180410799523999254165070257378255628091061485841019099941265857027002185214653250511138439068 : Int) * (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) = (-3465535086279445165664012809545245329175910125553769031219690864348656015379438432877457902990221383257606913437670998071956045284 : Int) * 477948425825 * 47896202430874984580697867821431565717863029105576394821846504403491860001212317898711775183773583443887042999267578125 := rfl
  have hBridge22 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0) = N3.frac (-3465535086279445165664012809545245329175910125553769031219690864348656015379438432877457902990221383257606913437670998071956045284) (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3465535086279445165664012809545245329175910125553769031219690864348656015379438432877457902990221383257606913437670998071956045284 : Int) * (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) = (-6931070172558890331328025619090490658351820251107538062439381728697312030758876865754915805980442766515213826875341996143912090568 : Int) * 1 * 22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) = N3.frac (-6931070172558890331328025619090490658351820251107538062439381728697312030758876865754915805980442766515213826875341996143912090568) (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67913085483373725226284127988740126546105814669143364179858268246950863397447056292555660436385921210797615463031383428991780330903400480747222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71807388063 : Int) * (18794447303488023777470908759062333182399390130123017903879812169540771196569287471144823912257390997497153362442512677947587351681 : Int) * (67913085483373725226284127988740126546105814669143364179858268246950863397447056292555660436385921210797615463031383428991780330903400480747222900390625 : Int) = (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * 477948425825 * 142092915916915239536209488233730027990527516806772954245576980391450928150877452034875441858844250145297809262915116389570295810699462890625 := rfl
  have hBridge32 : ((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) = N3.frac (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903) (67913085483373725226284127988740126546105814669143364179858268246950863397447056292555660436385921210797615463031383428991780330903400480747222900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (477948425825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-71807388063 : Int) * (-71807388063 : Int) * (228434697748595526930625 : Int) = (5156300980430274891969 : Int) * 477948425825 * 477948425825 := rfl
  have hBridge37 : (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) = N3.frac (5156300980430274891969) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082F04LogY ^ 2) = (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogY) := pow_two q11EdgeS003G014082F04LogY
  have hBridge39 : (q11EdgeS003G014082F04LogY ^ 2) = N3.frac (5156300980430274891969) (228434697748595526930625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 228434697748595526930625 - (5156300980430274891969 : Int) * 1) * (228434697748595526930625 : Int) = (223278396768165252038656 : Int) * 1 * 228434697748595526930625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2)) = N3.frac (223278396768165252038656) (228434697748595526930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (67913085483373725226284127988740126546105814669143364179858268246950863397447056292555660436385921210797615463031383428991780330903400480747222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (228434697748595526930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (66380129620217783086419245350937680118105791179279900252916858052604595995803012446460177145248845231376484608692331752232785018880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (223278396768165252038656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * 228434697748595526930625 * (66380129620217783086419245350937680118105791179279900252916858052604595995803012446460177145248845231376484608692331752232785018880000000000000000000000 : Int) = (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * 67913085483373725226284127988740126546105814669143364179858268246950863397447056292555660436385921210797615463031383428991780330903400480747222900390625 * (223278396768165252038656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))) = N3.frac (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903) (66380129620217783086419245350937680118105791179279900252916858052604595995803012446460177145248845231376484608692331752232785018880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (66380129620217783086419245350937680118105791179279900252916858052604595995803012446460177145248845231376484608692331752232785018880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * (33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 : Int) = (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * 1 * 66380129620217783086419245350937680118105791179279900252916858052604595995803012446460177145248845231376484608692331752232785018880000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2)))) = N3.frac (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903) (33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G014082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G014082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((812282075525 : Int) * 274877906944 - (203070518881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G014082F04LogUp - q11EdgeS003G014082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (812282075524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (203070518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (812282075524 : Int) = (1 : Int) * 1099511627776 * (203070518881 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082F04LogUp - q11EdgeS003G014082F04LogDown) / q11EdgeS003G014082F04LogDown) = N3.frac (1) (812282075524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (511126998075676929765428189202220136909414592080455231947459807005055389167683195837743364018416108281598931486930954492192444645376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6931070172558890331328025619090490658351820251107538062439381728697312030758876865754915805980442766515213826875341996143912090568 : Int) * 33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 - (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * 22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125) * (511126998075676929765428189202220136909414592080455231947459807005055389167683195837743364018416108281598931486930954492192444645376000000000000000000000 : Int) = (-154755823622443486104662097722954549614980658298819447118374066240849494531851142957741354962998732671304672707483335558659359829149792953781280435611767 : Int) * 22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 * 33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) = N3.frac (-154755823622443486104662097722954549614980658298819447118374066240849494531851142957741354962998732671304672707483335558659359829149792953781280435611767) (511126998075676929765428189202220136909414592080455231947459807005055389167683195837743364018416108281598931486930954492192444645376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (511126998075676929765428189202220136909414592080455231947459807005055389167683195837743364018416108281598931486930954492192444645376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (102225399615135385953085637840444027381882918416091046389491961401011077833536639167548672803683221656319786297386190898438488929075200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-154755823622443486104662097722954549614980658298819447118374066240849494531851142957741354962998732671304672707483335558659359829149792953781280435611767 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 511126998075676929765428189202220136909414592080455231947459807005055389167683195837743364018416108281598931486930954492192444645376000000000000000000000) * (102225399615135385953085637840444027381882918416091046389491961401011077833536639167548672803683221656319786297386190898438488929075200000000000000000000 : Int) = (394192320424580169435265851884117012801370843816045870180468805951752429732828569367301250035570503082893566445514878272169322707883224170057394902844597 : Int) * 511126998075676929765428189202220136909414592080455231947459807005055389167683195837743364018416108281598931486930954492192444645376000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogK : Rat) * L2.lo)) = N3.frac (394192320424580169435265851884117012801370843816045870180468805951752429732828569367301250035570503082893566445514878272169322707883224170057394902844597) (102225399615135385953085637840444027381882918416091046389491961401011077833536639167548672803683221656319786297386190898438488929075200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6931070172558890331328025619090490658351820251107538062439381728697312030758876865754915805980442766515213826875341996143912090568 : Int) * 33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 + (1349580170951168456861824701955254726834754768528275612552594505769764105812343679707900285541268337697200753234734797394179747336748022383903 : Int) * 22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125) * (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) = (-773779117904382084196830546258051743973794063561545001238515886871147918770712042493605848139977019383168039532047761795147640347045283679047206730937773 : Int) * 22891914554832237257715693605187139032817670843976395634380218099427865120780709931288764744475884290225094420614025592803955078125 * 33190064810108891543209622675468840059052895589639950126458429026302297997901506223230088572624422615688242304346165876116392509440000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) = N3.frac (-773779117904382084196830546258051743973794063561545001238515886871147918770712042493605848139977019383168039532047761795147640347045283679047206730937773) (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (812282075524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-773779117904382084196830546258051743973794063561545001238515886871147918770712042493605848139977019383168039532047761795147640347045283679047206730937773 : Int) * 812282075524 + (1 : Int) * 2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000) * (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) = (-773779117901235843417443958808822891887386540422160778294331204060088072051787563869450576487415494528455664502057459298666062485925283679047206730937773 : Int) * 2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 * 812282075524 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogUp - q11EdgeS003G014082F04LogDown) / q11EdgeS003G014082F04LogDown)) = N3.frac (-773779117901235843417443958808822891887386540422160778294331204060088072051787563869450576487415494528455664502057459298666062485925283679047206730937773) (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-773779117901235843417443958808822891887386540422160778294331204060088072051787563869450576487415494528455664502057459298666062485925283679047206730937773 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000) * (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Int) = (9854808010825485823002846636851145484114750692149149815916541713700383800886606179311939110891871241775539161093783658547311772301512213976059841357597267 : Int) * 2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogUp - q11EdgeS003G014082F04LogDown) / q11EdgeS003G014082F04LogDown)) + ((q11EdgeS003G014082F04LogK : Rat) * L2.hi)) = N3.frac (9854808010825485823002846636851145484114750692149149815916541713700383800886606179311939110891871241775539161093783658547311772301512213976059841357597267) (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (102225399615135385953085637840444027381882918416091046389491961401011077833536639167548672803683221656319786297386190898438488929075200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4239837080790 : Int) * 102225399615135385953085637840444027381882918416091046389491961401011077833536639167548672803683221656319786297386190898438488929075200000000000000000000 ≤ (394192320424580169435265851884117012801370843816045870180468805951752429732828569367301250035570503082893566445514878272169322707883224170057394902844597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1909257218456830109448413496586897562065543129568757168224139111939320151587254562566478250140112839567797366276098807194632157504908972708220236726272 rfl
  have hInt115 : (394192320424580169435265851884117012801370843816045870180468805951752429732828569367301250035570503082893566445514878272169322707883224170057394902844597 : Int) * 1099511627776 < ((4239837080790 : Int)+1) * 102225399615135385953085637840444027381882918416091046389491961401011077833536639167548672803683221656319786297386190898438488929075200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100316142396678555843637224343857129819817375286522289221267822289071757681949384604982194553543108816751988931110092091243856771570291027291779763273727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogK : Rat) * L2.lo))) = N3.frac (4239837080790) 1099511627776 := root129_rdn_cert (4239837080790 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4239837080881 : Int)-1) * 2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 < (9854808010825485823002846636851145484114750692149149815916541713700383800886606179311939110891871241775539161093783658547311772301512213976059841357597267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2017290582801745713863311803369538516967994264681004678102470211662762844894354355556624682103481961877279182696655989993331105108773265876096743418888191 rfl
  have hInt119 : (9854808010825485823002846636851145484114750692149149815916541713700383800886606179311939110891871241775539161093783658547311772301512213976059841357597267 : Int) * 1099511627776 ≤ (4239837080881 : Int) * 2555634990378384648827140946011100684547072960402276159737299035025276945838415979188716820092080541407994657434654772460962223226880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538344407576638934963829142641562167579078695721271481634828823362514100944061623632092137988598579530715474737998782467631118118106734123903256581111808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogUp - q11EdgeS003G014082F04LogDown) / q11EdgeS003G014082F04LogDown)) + ((q11EdgeS003G014082F04LogK : Rat) * L2.hi))) = N3.frac (4239837080881) 1099511627776 := root129_rup_cert (4239837080881 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082F04LogPositive.lo = N3.frac (2119918540395) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G014082F04LogPositive.hi = N3.frac (4239837080881) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4239837080790 : Int) * 549755813888 = (2119918540395 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogK : Rat) * L2.lo))) = q11EdgeS003G014082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4239837080881 : Int) * 1099511627776 = (4239837080881 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082F04LogY * q11EdgeS003G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082F04LogY) * q11EdgeS003G014082F04LogP6) / ((1 : Rat) - (q11EdgeS003G014082F04LogY ^ 2))))) + ((q11EdgeS003G014082F04LogUp - q11EdgeS003G014082F04LogDown) / q11EdgeS003G014082F04LogDown)) + ((q11EdgeS003G014082F04LogK : Rat) * L2.hi))) = q11EdgeS003G014082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082F04LogValue : QI := ⟨((2119918540395 : Rat) / 549755813888), ((4239837080881 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082F04LogValue_exact : logI q11EdgeS003G014082F04LogArgument = q11EdgeS003G014082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082F04LogArgument q11EdgeS003G014082F04LogK q11EdgeS003G014082F04LogPositive q11EdgeS003G014082F04LogValue q11EdgeS003G014082F04LogK_exact q11EdgeS003G014082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04LogArgument = N3.frac (1944882736378919630681030366418720482532521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (1944882736378919630681030366418720482532521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944882736378919630681030366418720482532520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F04LogPositive.lo = N3.frac (2119918540395) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G014082F04LogPositive.hi = N3.frac (4239837080881) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082F04LogValue.lo = N3.frac (2119918540395) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G014082F04LogValue.hi = N3.frac (4239837080881) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2119918540395 : Int) * 549755813888 = (2119918540395 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G014082F04LogPositive.lo = q11EdgeS003G014082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4239837080881 : Int) * 1099511627776 = (4239837080881 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082F04LogPositive.hi = q11EdgeS003G014082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082F04AtanMagnitude : Rat := ((1393531045549731595789 : Rat) / 54350358490000000000)
def q11EdgeS003G014082F04AtanReduced : Rat := ((54350358490000000000 : Rat) / 1393531045549731595789)
def q11EdgeS003G014082F04AtanRatio : Rat := ((54350358490000000000 : Rat) / 1393531045549731595789)
def q11EdgeS003G014082F04AtanDown : Rat := ((21441521279 : Rat) / 549755813888)
def q11EdgeS003G014082F04AtanUp : Rat := ((42883042559 : Rat) / 1099511627776)
def q11EdgeS003G014082F04AtanIndex : Nat := 0
theorem q11EdgeS003G014082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082F04AtanArgument = q11EdgeS003G014082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082F04AtanArgument = N3.frac (1393531045549731595789) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (1393531045549731595789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1393531045549731595789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082F04AtanMagnitude = N3.frac (1393531045549731595789) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1393531045549731595789 : Int) * 54350358490000000000 = (1393531045549731595789 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082F04AtanArgument = q11EdgeS003G014082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082F04AtanMagnitude = q11EdgeS003G014082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G014082F04AtanMagnitude = N3.frac (1393531045549731595789) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (1393531045549731595789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1339180687059731595788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (1393531045549731595789 : Int) = (54350358490000000000 : Int) * 1 * (1393531045549731595789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082F04AtanMagnitude) = N3.frac (54350358490000000000) (1393531045549731595789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082F04AtanReduced = N3.frac (54350358490000000000) (1393531045549731595789) := rfl
  have hInt14 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 1393531045549731595789 = (54350358490000000000 : Int) * 1393531045549731595789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082F04AtanMagnitude) = q11EdgeS003G014082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082F04AtanIndex_exact : atIdx q11EdgeS003G014082F04AtanReduced = q11EdgeS003G014082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G014082F04AtanReduced = N3.frac (54350358490000000000) (1393531045549731595789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1393531045549731595789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393531045549731595788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54350358490000000000 : Int) * 8 < (1 : Int) * 1393531045549731595789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958728177629731595788 rfl
  have hBridge13 : q11EdgeS003G014082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G014082F04AtanIndex]
theorem q11EdgeS003G014082F04AtanRatio_exact : (q11EdgeS003G014082F04AtanReduced - (q11EdgeS003G014082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082F04AtanReduced * ((q11EdgeS003G014082F04AtanIndex : Rat) / 4)) = q11EdgeS003G014082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G014082F04AtanReduced = N3.frac (54350358490000000000) (1393531045549731595789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G014082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G014082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 1 - (0 : Int) * 1393531045549731595789) * (1393531045549731595789 : Int) = (54350358490000000000 : Int) * 1393531045549731595789 * 1 := rfl
  have hBridge16 : (q11EdgeS003G014082F04AtanReduced - ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (54350358490000000000) (1393531045549731595789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1393531045549731595789 * 1 := rfl
  have hBridge22 : (q11EdgeS003G014082F04AtanReduced * ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082F04AtanReduced * ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54350358490000000000 : Int) * 1 * (1393531045549731595789 : Int) = (54350358490000000000 : Int) * 1393531045549731595789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F04AtanReduced - ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F04AtanReduced * ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54350358490000000000) (1393531045549731595789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082F04AtanRatio = N3.frac (54350358490000000000) (1393531045549731595789) := rfl
  have hInt35 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1393531045549731595789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54350358490000000000 : Int) * 1393531045549731595789 = (54350358490000000000 : Int) * 1393531045549731595789 := rfl
  have hBridge38 : ((q11EdgeS003G014082F04AtanReduced - ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F04AtanReduced * ((q11EdgeS003G014082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082F04AtanDown_exact : rdn q11EdgeS003G014082F04AtanRatio = q11EdgeS003G014082F04AtanDown := by
  have hBridge1 : q11EdgeS003G014082F04AtanRatio = N3.frac (54350358490000000000) (1393531045549731595789) := rfl
  have hInt2 : 0 < (1393531045549731595789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42883042558 : Int) * 1393531045549731595789 ≤ (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345664890543059411738 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 < ((42883042558 : Int)+1) * 1393531045549731595789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47866155006672184050 rfl
  have hBridge5 : (rdn q11EdgeS003G014082F04AtanRatio) = N3.frac (42883042558) 1099511627776 := root129_rdn_cert (42883042558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42883042558 : Int) * 549755813888 = (21441521279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082F04AtanRatio) = q11EdgeS003G014082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082F04AtanUp_exact : rup q11EdgeS003G014082F04AtanRatio = q11EdgeS003G014082F04AtanUp := by
  have hBridge1 : q11EdgeS003G014082F04AtanRatio = N3.frac (54350358490000000000) (1393531045549731595789) := rfl
  have hInt2 : 0 < (1393531045549731595789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42883042559 : Int)-1) * 1393531045549731595789 < (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1345664890543059411737 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 ≤ (42883042559 : Int) * 1393531045549731595789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47866155006672184051 rfl
  have hBridge5 : (rup q11EdgeS003G014082F04AtanRatio) = N3.frac (42883042559) 1099511627776 := root129_rup_cert (42883042559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F04AtanUp = N3.frac (42883042559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42883042559 : Int) * 1099511627776 = (42883042559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082F04AtanRatio) = q11EdgeS003G014082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082F04AtanH0 : Rat := ((8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G014082F04AtanH1 : Rat := ((9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G014082F04AtanH2 : Rat := ((19110878249796795845954921616709802975119161264631045678280128338755582917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G014082F04AtanH3 : Rat := ((9032355736310469927253533379474194174593794218559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G014082F04AtanH4 : Rat := ((3320408354427409942279415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G014082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F04AtanP1 : Rat := ((459738834757809795841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G014082F04AtanP2 : Rat := ((211359796184468740441714465460578100897281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G014082F04AtanP3 : Rat := ((97170306412495831635670080280961508303147457385158013522008321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G014082F04AtanP4 : Rat := ((44672963443140166730304154820146288857117851114704835061129180765475957097313192961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G014082F04AtanP5 : Rat := ((20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G014082F04AtanP6 : Rat := ((9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G014082F04AtanH6_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 6 0 = q11EdgeS003G014082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082F04AtanH5_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 5 1 = q11EdgeS003G014082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-459738834757809795841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH6)) = q11EdgeS003G014082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F04AtanDown ^ 2) 5 0 q11EdgeS003G014082F04AtanH6 q11EdgeS003G014082F04AtanH5 q11EdgeS003G014082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2fec620dddd4d89 : q11EdgeS003G014082F04AtanH4 = N3.frac (3320408354427409942279415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanH4_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 4 2 = q11EdgeS003G014082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH4 = N3.frac (3320408354427409942279415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d2fec620dddd4d89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-459738834757809795841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-459738834757809795841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH5) = N3.frac (-459738834757809795841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-459738834757809795841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320408354427409942279415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH5)) = N3.frac (3320408354427409942279415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320408354427409942279415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320408354427409942279415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH5)) = q11EdgeS003G014082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F04AtanDown ^ 2) 4 1 q11EdgeS003G014082F04AtanH5 q11EdgeS003G014082F04AtanH4 q11EdgeS003G014082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a01fb6107f3edf88 : q11EdgeS003G014082F04AtanH3 = N3.frac (9032355736310469927253533379474194174593794218559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanH3_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 3 3 = q11EdgeS003G014082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH3 = N3.frac (9032355736310469927253533379474194174593794218559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a01fb6107f3edf88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F04AtanH4 = N3.frac (3320408354427409942279415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d2fec620dddd4d89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-459738834757809795841 : Int) * (3320408354427409942279415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1526520667784554161680931851115287075326913015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH4) = N3.frac (-1526520667784554161680931851115287075326913015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1526520667784554161680931851115287075326913015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032355736310469927253533379474194174593794218559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH4)) = N3.frac (9032355736310469927253533379474194174593794218559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032355736310469927253533379474194174593794218559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032355736310469927253533379474194174593794218559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH4)) = q11EdgeS003G014082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F04AtanDown ^ 2) 3 2 q11EdgeS003G014082F04AtanH4 q11EdgeS003G014082F04AtanH3 q11EdgeS003G014082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_752791bb4796ba77 : q11EdgeS003G014082F04AtanH2 = N3.frac (19110878249796795845954921616709802975119161264631045678280128338755582917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanH2_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 2 4 = q11EdgeS003G014082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH2 = N3.frac (19110878249796795845954921616709802975119161264631045678280128338755582917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_752791bb4796ba77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F04AtanH3 = N3.frac (9032355736310469927253533379474194174593794218559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a01fb6107f3edf88
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-459738834757809795841 : Int) * (9032355736310469927253533379474194174593794218559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4152524701329394562844326704422315815062561245053170526077761923213119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH3) = N3.frac (-4152524701329394562844326704422315815062561245053170526077761923213119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4152524701329394562844326704422315815062561245053170526077761923213119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110878249796795845954921616709802975119161264631045678280128338755582917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH3)) = N3.frac (19110878249796795845954921616709802975119161264631045678280128338755582917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110878249796795845954921616709802975119161264631045678280128338755582917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110878249796795845954921616709802975119161264631045678280128338755582917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH3)) = q11EdgeS003G014082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F04AtanDown ^ 2) 2 3 q11EdgeS003G014082F04AtanH3 q11EdgeS003G014082F04AtanH2 q11EdgeS003G014082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae5df9dc74092be0 : q11EdgeS003G014082F04AtanH1 = N3.frac (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanH1_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 1 5 = q11EdgeS003G014082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH1 = N3.frac (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae5df9dc74092be0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F04AtanH2 = N3.frac (19110878249796795845954921616709802975119161264631045678280128338755582917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_752791bb4796ba77
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-459738834757809795841 : Int) * (19110878249796795845954921616709802975119161264631045678280128338755582917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8786012897759950403976076540386615772199027657577828380930453427477658125651545556330717248197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH2) = N3.frac (-8786012897759950403976076540386615772199027657577828380930453427477658125651545556330717248197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8786012897759950403976076540386615772199027657577828380930453427477658125651545556330717248197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH2)) = N3.frac (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH2)) = q11EdgeS003G014082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F04AtanDown ^ 2) 1 4 q11EdgeS003G014082F04AtanH2 q11EdgeS003G014082F04AtanH1 q11EdgeS003G014082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_083c277ce95f7f5e : q11EdgeS003G014082F04AtanH0 = N3.frac (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanH0_exact : hsum (-q11EdgeS003G014082F04AtanDown ^ 2) 0 6 = q11EdgeS003G014082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge8 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (-459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F04AtanH0 = N3.frac (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_083c277ce95f7f5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F04AtanH1 = N3.frac (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae5df9dc74092be0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-459738834757809795841 : Int) * (9628186746823533585401688261841772338782971766568726661028573675614177745298722810992580260922683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4426451355815238767241775524738083227208576065715951496836703562399353338676990804264842062764346924667246914515961403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH1) = N3.frac (-4426451355815238767241775524738083227208576065715951496836703562399353338676990804264842062764346924667246914515961403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4426451355815238767241775524738083227208576065715951496836703562399353338676990804264842062764346924667246914515961403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH1)) = N3.frac (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F04AtanDown ^ 2)) * q11EdgeS003G014082F04AtanH1)) = q11EdgeS003G014082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F04AtanDown ^ 2) 0 5 q11EdgeS003G014082F04AtanH1 q11EdgeS003G014082F04AtanH0 q11EdgeS003G014082F04AtanH1_exact hBridge33
theorem q11EdgeS003G014082F04AtanP0_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0317283525cd2480 : q11EdgeS003G014082F04AtanP1 = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanP1_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP1 = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0317283525cd2480
  have hBridge2 : q11EdgeS003G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge10 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (459738834757809795841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04AtanP0 * (q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (459738834757809795841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (459738834757809795841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F04AtanP0 * (q11EdgeS003G014082F04AtanDown ^ 2)) = q11EdgeS003G014082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04AtanDown ^ 2) 0 q11EdgeS003G014082F04AtanP0 q11EdgeS003G014082F04AtanP1 q11EdgeS003G014082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc42fe4cb13bd78e : q11EdgeS003G014082F04AtanP2 = N3.frac (211359796184468740441714465460578100897281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanP2_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP2 = N3.frac (211359796184468740441714465460578100897281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc42fe4cb13bd78e
  have hBridge2 : q11EdgeS003G014082F04AtanP1 = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0317283525cd2480
  have hBridge3 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge10 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (459738834757809795841 : Int) * (459738834757809795841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (211359796184468740441714465460578100897281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04AtanP1 * (q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (211359796184468740441714465460578100897281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211359796184468740441714465460578100897281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (211359796184468740441714465460578100897281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F04AtanP1 * (q11EdgeS003G014082F04AtanDown ^ 2)) = q11EdgeS003G014082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04AtanDown ^ 2) 1 q11EdgeS003G014082F04AtanP1 q11EdgeS003G014082F04AtanP2 q11EdgeS003G014082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c86dae867b5435cc : q11EdgeS003G014082F04AtanP3 = N3.frac (97170306412495831635670080280961508303147457385158013522008321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanP3_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP3 = N3.frac (97170306412495831635670080280961508303147457385158013522008321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c86dae867b5435cc
  have hBridge2 : q11EdgeS003G014082F04AtanP2 = N3.frac (211359796184468740441714465460578100897281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc42fe4cb13bd78e
  have hBridge3 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge10 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211359796184468740441714465460578100897281 : Int) * (459738834757809795841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (97170306412495831635670080280961508303147457385158013522008321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04AtanP2 * (q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (97170306412495831635670080280961508303147457385158013522008321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97170306412495831635670080280961508303147457385158013522008321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (97170306412495831635670080280961508303147457385158013522008321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F04AtanP2 * (q11EdgeS003G014082F04AtanDown ^ 2)) = q11EdgeS003G014082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04AtanDown ^ 2) 2 q11EdgeS003G014082F04AtanP2 q11EdgeS003G014082F04AtanP3 q11EdgeS003G014082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34eea02bb571651a : q11EdgeS003G014082F04AtanP4 = N3.frac (44672963443140166730304154820146288857117851114704835061129180765475957097313192961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanP4_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP4 = N3.frac (44672963443140166730304154820146288857117851114704835061129180765475957097313192961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34eea02bb571651a
  have hBridge2 : q11EdgeS003G014082F04AtanP3 = N3.frac (97170306412495831635670080280961508303147457385158013522008321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c86dae867b5435cc
  have hBridge3 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge10 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97170306412495831635670080280961508303147457385158013522008321 : Int) * (459738834757809795841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (44672963443140166730304154820146288857117851114704835061129180765475957097313192961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04AtanP3 * (q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (44672963443140166730304154820146288857117851114704835061129180765475957097313192961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44672963443140166730304154820146288857117851114704835061129180765475957097313192961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (44672963443140166730304154820146288857117851114704835061129180765475957097313192961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F04AtanP3 * (q11EdgeS003G014082F04AtanDown ^ 2)) = q11EdgeS003G014082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04AtanDown ^ 2) 3 q11EdgeS003G014082F04AtanP3 q11EdgeS003G014082F04AtanP4 q11EdgeS003G014082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5952c8dd803a95b : q11EdgeS003G014082F04AtanP5 = N3.frac (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanP5_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP5 = N3.frac (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5952c8dd803a95b
  have hBridge2 : q11EdgeS003G014082F04AtanP4 = N3.frac (44672963443140166730304154820146288857117851114704835061129180765475957097313192961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34eea02bb571651a
  have hBridge3 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge10 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44672963443140166730304154820146288857117851114704835061129180765475957097313192961 : Int) * (459738834757809795841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04AtanP4 * (q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F04AtanP4 * (q11EdgeS003G014082F04AtanDown ^ 2)) = q11EdgeS003G014082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04AtanDown ^ 2) 4 q11EdgeS003G014082F04AtanP4 q11EdgeS003G014082F04AtanP5 q11EdgeS003G014082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70e6bca027e61372 : q11EdgeS003G014082F04AtanP6 = N3.frac (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanP6_exact : (q11EdgeS003G014082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G014082F04AtanP6 = N3.frac (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70e6bca027e61372
  have hBridge2 : q11EdgeS003G014082F04AtanP5 = N3.frac (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5952c8dd803a95b
  have hBridge3 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21441521279 : Int) * (21441521279 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (459738834757809795841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F04AtanDown ^ 2) = (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanDown) := pow_two q11EdgeS003G014082F04AtanDown
  have hBridge10 : (q11EdgeS003G014082F04AtanDown ^ 2) = N3.frac (459738834757809795841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20537896158527494857614130764208026620687668704626293098076953619145027201765711013816133201411248275201 : Int) * (459738834757809795841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F04AtanP5 * (q11EdgeS003G014082F04AtanDown ^ 2)) = N3.frac (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F04AtanP5 * (q11EdgeS003G014082F04AtanDown ^ 2)) = q11EdgeS003G014082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F04AtanDown ^ 2) 5 q11EdgeS003G014082F04AtanP5 q11EdgeS003G014082F04AtanP6 q11EdgeS003G014082F04AtanP5_exact hBridge19
def q11EdgeS003G014082F04AtanSeries : QI := ⟨((735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Rat) / (45045 * 2 ^ 507)), ((735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G014082F04AtanShifted : QI := ⟨((735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Rat) / (45045 * 2 ^ 507)), ((735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G014082F04AtanPositive : QI := ⟨((551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G014082F04AtanValue : QI := ⟨((1684247507617 : Rat) / 1099511627776), ((1684247507619 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a632b14853064086 : q11EdgeS003G014082F04AtanSeries.lo = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d43c2f3dd91a48d : q11EdgeS003G014082F04AtanSeries.hi = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanSeries_exact : atser q11EdgeS003G014082F04AtanRatio = q11EdgeS003G014082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082F04AtanRatio q11EdgeS003G014082F04AtanDown q11EdgeS003G014082F04AtanUp q11EdgeS003G014082F04AtanH0 q11EdgeS003G014082F04AtanP6 q11EdgeS003G014082F04AtanSeries
    q11EdgeS003G014082F04AtanDown_exact q11EdgeS003G014082F04AtanUp_exact q11EdgeS003G014082F04AtanH0_exact q11EdgeS003G014082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04AtanDown = N3.frac (21441521279) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082F04AtanUp = N3.frac (42883042559) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082F04AtanH0 = N3.frac (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_083c277ce95f7f5e
  have hBridge7 : q11EdgeS003G014082F04AtanP6 = N3.frac (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_70e6bca027e61372
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21441521279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21441521279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G014082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21441521279 : Int) * (8733362442756624471347758157083109714187274404552701501587376841763131906708544434382962842620514545580610576215923554757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (187256576653585583020615082334043321508238052336228803723220992830456008655375098340939317025114090750995677079746176197959537174203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanH0) = N3.frac (187256576653585583020615082334043321508238052336228803723220992830456008655375098340939317025114090750995677079746176197959537174203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21441521279 : Int) * (9442068448298328537677895548694268890817071051919997762731242403992138494469569855413251946499703468198938644145033193239041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) = N3.frac (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) / (13 : Rat)) = N3.frac (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((187256576653585583020615082334043321508238052336228803723220992830456008655375098340939317025114090750995677079746176197959537174203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanH0) - ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) / (13 : Rat))) = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((187256576653585583020615082334043321508238052336228803723220992830456008655375098340939317025114090750995677079746176197959537174203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (202452311551963122680753550655267547087801956656197545835234327163304552077884305872820194949461561480577642743651137974996216535053439 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735732758829788153273228948726340879237011785963745963839417074009769515350291160589181476002955902793646056411042814941598590737050983547059254189979093751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanH0) + ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) / (13 : Rat))) = N3.frac (735732758829788153273228948726340879237011785963745963839417074009769515350291160589181476002955902793646056411042814941598590737050983547059254189979093751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42883042559 : Int) * 549755813888 - (21441521279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G014082F04AtanUp - q11EdgeS003G014082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((735732758829788153273228948726340879237011785963745963839417074009769515350291160589181476002955902793646056411042814941598590737050983547059254189979093751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanH0) + ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F04AtanUp - q11EdgeS003G014082F04AtanDown)) = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G014082F04AtanSeries.lo = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a632b14853064086
  have hBridge52 : q11EdgeS003G014082F04AtanSeries.hi = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d43c2f3dd91a48d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanH0) - ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) / (13 : Rat))) = q11EdgeS003G014082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanH0) + ((q11EdgeS003G014082F04AtanDown * q11EdgeS003G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F04AtanUp - q11EdgeS003G014082F04AtanDown)) = q11EdgeS003G014082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d02786aefda57bff : q11EdgeS003G014082F04AtanShifted.lo = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ded65543a6800041 : q11EdgeS003G014082F04AtanShifted.hi = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanShifted_exact : atanS q11EdgeS003G014082F04AtanReduced = q11EdgeS003G014082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082F04AtanReduced q11EdgeS003G014082F04AtanRatio q11EdgeS003G014082F04AtanIndex q11EdgeS003G014082F04AtanSeries q11EdgeS003G014082F04AtanShifted
    q11EdgeS003G014082F04AtanIndex_exact q11EdgeS003G014082F04AtanRatio_exact q11EdgeS003G014082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04AtanSeries.lo = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a632b14853064086
  have hBridge5 : q11EdgeS003G014082F04AtanSeries.hi = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d43c2f3dd91a48d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G014082F04AtanSeries.lo) = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G014082F04AtanSeries.hi) = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G014082F04AtanShifted.lo = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d02786aefda57bff
  have hBridge17 : q11EdgeS003G014082F04AtanShifted.hi = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ded65543a6800041
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G014082F04AtanSeries.lo) = q11EdgeS003G014082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G014082F04AtanSeries.hi) = q11EdgeS003G014082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G014082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a783c976b1ae31dc : q11EdgeS003G014082F04AtanPositive.lo = N3.frac (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ca16ab0ab5a37ba : q11EdgeS003G014082F04AtanPositive.hi = N3.frac (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F04AtanPositive_exact : atanP q11EdgeS003G014082F04AtanMagnitude = q11EdgeS003G014082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082F04AtanMagnitude q11EdgeS003G014082F04AtanReduced q11EdgeS003G014082F04AtanShifted q11EdgeS003G014082F04AtanPositive
    q11EdgeS003G014082F04AtanReduced_exact q11EdgeS003G014082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04AtanMagnitude = N3.frac (1393531045549731595789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (1393531045549731595789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1339180687059731595788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082F04AtanShifted.lo = N3.frac (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d02786aefda57bff
  have hBridge24 : q11EdgeS003G014082F04AtanShifted.hi = N3.frac (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ded65543a6800041
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (735732758846953578498934987552339908438187710798028874402935582980771801146961676943568236544742913097905699458026995131096120196075086826413934464835275511 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F04AtanShifted.hi) = N3.frac (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (735732758829788151870234429671236439059389679922741862520949514382320522712117273347480930103217663095002105411274193881195526523548597380335473602058761481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F04AtanShifted.lo) = N3.frac (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082F04AtanPositive.lo = N3.frac (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a783c976b1ae31dc
  have hBridge46 : q11EdgeS003G014082F04AtanPositive.hi = N3.frac (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca16ab0ab5a37ba
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F04AtanShifted.hi) = q11EdgeS003G014082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F04AtanShifted.lo) = q11EdgeS003G014082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082F04AtanValue_exact : atanI q11EdgeS003G014082F04AtanArgument = q11EdgeS003G014082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082F04AtanArgument q11EdgeS003G014082F04AtanMagnitude q11EdgeS003G014082F04AtanPositive q11EdgeS003G014082F04AtanValue
    q11EdgeS003G014082F04AtanMagnitude_exact q11EdgeS003G014082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04AtanArgument = N3.frac (1393531045549731595789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (1393531045549731595789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1393531045549731595789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F04AtanPositive.lo = N3.frac (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a783c976b1ae31dc
  have hBridge10 : q11EdgeS003G014082F04AtanPositive.hi = N3.frac (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca16ab0ab5a37ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684247507617 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23213796423466934037983605462095237685285627830376662731414556064987562441696970977569805096221938391118559809204350319129006686700857199802703102045265742201263275114496 rfl
  have hInt13 : (551430218764924669110612198946292307213430143185326330560558811095431864856900337951573321848127611099339306599030017198829598914954795747655465958934628543713773675101221 : Int) * 1099511627776 < ((1684247507617 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 336771262005931773322231555410949693495375116710663018524139300565604104694652065459727317239765250961571114718446878681384155718351407277949209801429934257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G014082F04AtanPositive.lo) = N3.frac (1684247507617) 1099511627776 := root129_rdn_cert (1684247507617 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684247507619 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23213827825433338136220688248603004531900646532816422617366884019815083930446676580191761655436003348795602495163218552305801831677779951448021520435007210190240871350271 rfl
  have hInt17 : (551430218765252073642531077139919087992716227818337013664528560523521342102954039615327921007965645382228146528313117842284571672521306772534711398622100598181085485712347 : Int) * 1099511627776 ≤ (1684247507619 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336771230603965369223994472624441926648760098008223258638186972610776583205902359857105360680551186003894072032488010448207360573374484526303891383040192789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G014082F04AtanPositive.hi) = N3.frac (1684247507619) 1099511627776 := root129_rup_cert (1684247507619 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082F04AtanValue.lo = N3.frac (1684247507617) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082F04AtanValue.hi = N3.frac (1684247507619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684247507617 : Int) * 1099511627776 = (1684247507617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082F04AtanPositive.lo) = q11EdgeS003G014082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684247507619 : Int) * 1099511627776 = (1684247507619 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082F04AtanPositive.hi) = q11EdgeS003G014082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082F04 : EV := ⟨⟨((3731226139633 : Rat) / 549755813888), ((7462452279581 : Rat) / 1099511627776)⟩, ⟨((2119918540395 : Rat) / 1099511627776), ((4239837080881 : Rat) / 2199023255552)⟩, ⟨((1684247507617 : Rat) / 1099511627776), ((1684247507619 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082F04AtU_exact : edge q11EdgeS003G014082F04U q11EdgeS003G014082Y = q11EdgeS003G014082F04 := by
  refine q11Edge082_exact q11EdgeS003G014082F04U q11EdgeS003G014082Y q11EdgeS003G014082F04LogArgument q11EdgeS003G014082F04AtanArgument q11EdgeS003G014082F04LogValue q11EdgeS003G014082F04AtanValue q11EdgeS003G014082F04
    q11EdgeS003G014082F04LogArgument_exact q11EdgeS003G014082F04AtanArgument_exact q11EdgeS003G014082F04LogValue_exact q11EdgeS003G014082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F04U = N3.frac (1393531045549731595789) (202816461802779805000) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (202816461802779805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202816461802779804999 rfl
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (1393531045549731595789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1393531045549731595789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082F04LogValue.lo = N3.frac (2119918540395) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G014082F04LogValue.hi = N3.frac (4239837080881) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2119918540395 : Int) * (1099511627776 : Int) = (2119918540395 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) = N3.frac (2119918540395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4239837080881 : Int) * (2199023255552 : Int) = (4239837080881 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) = N3.frac (4239837080881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082F04AtanValue.lo = N3.frac (1684247507617) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082F04AtanValue.hi = N3.frac (1684247507619) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2119918540395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1020406912619 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) - (1 : Rat)) = N3.frac (1020406912619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1393531045549731595789 : Int) * (1020406912619 : Int) * (222999058056543350877249863680000 : Int) = (1421968711828128677283169551361391 : Int) * 202816461802779805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) - (1 : Rat))) = N3.frac (1421968711828128677283169551361391) (222999058056543350877249863680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1684247507617 : Int) * (348436028213348985745702912 : Int) = (143030399726363993153640625 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.lo) = N3.frac (143030399726363993153640625) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1421968711828128677283169551361391 : Int) * 348436028213348985745702912 + (143030399726363993153640625 : Int) * 222999058056543350877249863680000) * (222999058056543350877249863680000 : Int) = (1513508167653001632901499551361391 : Int) * 222999058056543350877249863680000 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.lo)) = N3.frac (1513508167653001632901499551361391) (222999058056543350877249863680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4239837080881 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2040813825329 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) - (1 : Rat)) = N3.frac (2040813825329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1393531045549731595789 : Int) * (2040813825329 : Int) * (445998116113086701754499727360000 : Int) = (2843937423783068679711364677939581 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) - (1 : Rat))) = N3.frac (2843937423783068679711364677939581) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1684247507619 : Int) * (348436028213348985745702912 : Int) = (143030399726533838023921875 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.hi) = N3.frac (143030399726533838023921875) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2843937423783068679711364677939581 : Int) * 348436028213348985745702912 + (143030399726533838023921875 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (3027016335433031992381984677939581 : Int) * 445998116113086701754499727360000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.hi)) = N3.frac (3027016335433031992381984677939581) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (222999058056543350877249863680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7462452279266 : Int) * 222999058056543350877249863680000 ≤ (1513508167653001632901499551361391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199945864643343784092944790716416 rfl
  have hInt80 : (1513508167653001632901499551361391 : Int) * 1099511627776 < ((7462452279266 : Int)+1) * 222999058056543350877249863680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23053193413199566784305072963583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.lo))) = N3.frac (7462452279266) 1099511627776 := root129_rdn_cert (7462452279266 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7462452279581 : Int)-1) * 445998116113086701754499727360000 < (3027016335433031992381984677939581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26045204950328858719327780601855 rfl
  have hInt84 : (3027016335433031992381984677939581 : Int) * 1099511627776 ≤ (7462452279581 : Int) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419952911162757843035171946758144 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.hi))) = N3.frac (7462452279581) 1099511627776 := root129_rup_cert (7462452279581 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082F04.g.lo = N3.frac (3731226139633) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7462452279266 : Int) * 549755813888 = (3731226139633 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.lo))) = q11EdgeS003G014082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082F04.g.hi = N3.frac (7462452279581) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7462452279581 : Int) * 1099511627776 = (7462452279581 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F04AtanValue.hi))) = q11EdgeS003G014082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082F04.l.lo = N3.frac (2119918540395) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2119918540395 : Int) * 1099511627776 = (2119918540395 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.lo) = q11EdgeS003G014082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082F04.l.hi = N3.frac (4239837080881) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4239837080881 : Int) * 2199023255552 = (4239837080881 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F04LogValue.hi) = q11EdgeS003G014082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082F04.a.lo = N3.frac (1684247507617) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684247507617 : Int) * 1099511627776 = (1684247507617 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082F04AtanValue.lo = q11EdgeS003G014082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082F04.a.hi = N3.frac (1684247507619) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684247507619 : Int) * 1099511627776 = (1684247507619 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082F04AtanValue.hi = q11EdgeS003G014082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082F04_exact : edge (q11EdgeS003G014082X + frequencyEdge 4) q11EdgeS003G014082Y = q11EdgeS003G014082F04 := by
  rw [q11EdgeS003G014082F04U_exact]
  exact q11EdgeS003G014082F04AtU_exact

end Li2Lean.P0.Q11Data
end
