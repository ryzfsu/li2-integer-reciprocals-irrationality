/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082P02U : Rat := ((9530446093376294468069 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082P02LogArgument : Rat := ((90892066855372314060995526135533331660588761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082P02AtanArgument : Rat := ((9530446093376294468069 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082P02U_exact : q11EdgeS000G028082X - pinnedEdge 2 = q11EdgeS000G028082P02U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (16 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (9530446093376294468069 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 2) = N3.frac (9530446093376294468069) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P02U = N3.frac (9530446093376294468069) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9530446093376294468069 : Int) * 5002389890224093405000 = (9530446093376294468069 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 2) = q11EdgeS000G028082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P02LogArgument_exact : q11EdgeS000G028082P02U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P02LogArgument := by
  have hBridge1 : q11EdgeS000G028082P02U = N3.frac (9530446093376294468069) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9530446093376294468069 : Int) * (9530446093376294468069 : Int) * (25023904613816217267225568754164494025000000 : Int) = (90829402738751472935193026135533331660588761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082P02U * q11EdgeS000G028082P02U) = N3.frac (90829402738751472935193026135533331660588761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02U ^ 2) = (q11EdgeS000G028082P02U * q11EdgeS000G028082P02U) := pow_two q11EdgeS000G028082P02U
  have hBridge8 : (q11EdgeS000G028082P02U ^ 2) = N3.frac (90829402738751472935193026135533331660588761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90829402738751472935193026135533331660588761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (90892066855372314060995526135533331660588761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P02U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (90892066855372314060995526135533331660588761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P02LogArgument = N3.frac (90892066855372314060995526135533331660588761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90892066855372314060995526135533331660588761 : Int) * 25023904613816217267225568754164494025000000 = (90892066855372314060995526135533331660588761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082P02U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P02AtanArgument_exact : q11EdgeS000G028082P02U / q11EdgeS000G028082Y = q11EdgeS000G028082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P02U = N3.frac (9530446093376294468069) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9530446093376294468069 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (9530446093376294468069 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P02U / q11EdgeS000G028082Y) = N3.frac (9530446093376294468069) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P02AtanArgument = N3.frac (9530446093376294468069) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9530446093376294468069 : Int) * 250328018050000000000 = (9530446093376294468069 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P02U / q11EdgeS000G028082Y) = q11EdgeS000G028082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P02LogK : Int := 2
def q11EdgeS000G028082P02LogDown : Rat := ((249603543897 : Rat) / 274877906944)
def q11EdgeS000G028082P02LogUp : Rat := ((998414175589 : Rat) / 1099511627776)
def q11EdgeS000G028082P02LogY : Rat := ((-25274363047 : Rat) / 524481450841)
theorem q11EdgeS000G028082P02LogK_exact : logRed q11EdgeS000G028082P02LogArgument = q11EdgeS000G028082P02LogK := by
  have hBridge1 : q11EdgeS000G028082P02LogArgument = N3.frac (90892066855372314060995526135533331660588761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3058077366748868873803292445717422740467159 : Int) * 90892066855372314060995526135533331660588761 + (11107578004192615002937202017606170647485765 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P02LogArgument.num = (90892066855372314060995526135533331660588761 : Int) ∧ q11EdgeS000G028082P02LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-3058077366748868873803292445717422740467159) (11107578004192615002937202017606170647485765) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90892066855372314060995526135533331660588761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90892066855372314060995526135533331660588761 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90892066855372314060995526135533331660588761 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25023904613816217267225568754164494025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25023904613816217267225568754164494025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25023904613816217267225568754164494025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90892066855372314060995526135533331660588761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (90892066855372314060995526135533331660588761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P02LogArgument / pow2z (2 : Int)) = N3.frac (90892066855372314060995526135533331660588761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100095618455264869068902275016657976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100095618455264869068902275016657976099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90892066855372314060995526135533331660588761 : Int) * 3 ≤ (4 : Int) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127706273254942534092622521660031909418233717 rfl
  have hBridge42 : (q11EdgeS000G028082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100095618455264869068902275016657976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100095618455264869068902275016657976099999999 rfl
  have hInt45 : (2 : Int) * 100095618455264869068902275016657976100000000 ≤ (90892066855372314060995526135533331660588761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72484963655587204045182028373284042781766283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90892066855372314060995526135533331660588761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G028082P02LogDown_exact : rdn (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK) = q11EdgeS000G028082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogArgument = N3.frac (90892066855372314060995526135533331660588761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90892066855372314060995526135533331660588761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (90892066855372314060995526135533331660588761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK) = N3.frac (90892066855372314060995526135533331660588761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100095618455264869068902275016657976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998414175588 : Int) * 100095618455264869068902275016657976100000000 ≤ (90892066855372314060995526135533331660588761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91158294122257813439582113192318306841025536 rfl
  have hInt18 : (90892066855372314060995526135533331660588761 : Int) * 1099511627776 < ((998414175588 : Int)+1) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8937324333007055629320161824339669258974463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK)) = N3.frac (998414175588) 1099511627776 := root129_rdn_cert (998414175588 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P02LogDown = N3.frac (249603543897) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998414175588 : Int) * 274877906944 = (249603543897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK)) = q11EdgeS000G028082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P02LogUp_exact : rup (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK) = q11EdgeS000G028082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogArgument = N3.frac (90892066855372314060995526135533331660588761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100095618455264869068902275016657976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90892066855372314060995526135533331660588761 : Int) * 1 * (100095618455264869068902275016657976100000000 : Int) = (90892066855372314060995526135533331660588761 : Int) * 25023904613816217267225568754164494025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK) = N3.frac (90892066855372314060995526135533331660588761) (100095618455264869068902275016657976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100095618455264869068902275016657976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998414175589 : Int)-1) * 100095618455264869068902275016657976100000000 < (90892066855372314060995526135533331660588761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91158294122257813439582113192318306841025535 rfl
  have hInt18 : (90892066855372314060995526135533331660588761 : Int) * 1099511627776 ≤ (998414175589 : Int) * 100095618455264869068902275016657976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8937324333007055629320161824339669258974464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK)) = N3.frac (998414175589) 1099511627776 := root129_rup_cert (998414175589 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P02LogUp = N3.frac (998414175589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998414175589 : Int) * 1099511627776 = (998414175589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P02LogArgument / pow2z q11EdgeS000G028082P02LogK)) = q11EdgeS000G028082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P02LogY_exact : logCoordinate q11EdgeS000G028082P02LogDown = q11EdgeS000G028082P02LogY := by
  have hBridge1 : q11EdgeS000G028082P02LogDown = N3.frac (249603543897) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((249603543897 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25274363047 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P02LogDown - (1 : Rat)) = N3.frac (-25274363047) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((249603543897 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (524481450841 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P02LogDown + (1 : Rat)) = N3.frac (524481450841) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25274363047 : Int) * 274877906944 * (524481450841 : Int) = (-25274363047 : Int) * 274877906944 * (524481450841 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P02LogDown - (1 : Rat)) / (q11EdgeS000G028082P02LogDown + (1 : Rat))) = N3.frac (-25274363047) (524481450841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P02LogDown = ((q11EdgeS000G028082P02LogDown - (1 : Rat)) / (q11EdgeS000G028082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P02LogDown = N3.frac (-25274363047) (524481450841) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt23 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25274363047 : Int) * 524481450841 = (-25274363047 : Int) * 524481450841 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P02LogDown = q11EdgeS000G028082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P02LogH0 : Rat := ((5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388 : Rat) / 5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465)
def q11EdgeS000G028082P02LogH1 : Rat := ((6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947 : Rat) / 19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265)
def q11EdgeS000G028082P02LogH2 : Rat := ((14448910805703654108573039710595569142491962333023665901837847003139368288 : Rat) / 72124703111907988297102254646930178163479218743143810275615294232895727065)
def q11EdgeS000G028082P02LogH3 : Rat := ((7504830918012109683470216270168113708117637212175 : Rat) / 52438923499586827436033098113025717040799951581973)
def q11EdgeS000G028082P02LogH4 : Rat := ((3031637855885967327797972 : Rat) / 27232998435351749661120819)
def q11EdgeS000G028082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P02LogP1 : Rat := ((638793427431559124209 : Rat) / 275080792276280299607281)
def q11EdgeS000G028082P02LogP2 : Rat := ((408057042929758592999414826174039089875681 : Rat) / 75669442279346071336267096844192953882828212961)
def q11EdgeS000G028082P02LogP3 : Rat := ((260664157040687351978875339704943269486805549787667331047461329 : Rat) / 20815210133306778729322440013544062962043064572335875981418555334169041)
def q11EdgeS000G028082P02LogP4 : Rat := ((166510550284578847331297284655296644627913730279238012683197781297767368756035213761 : Rat) / 5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521)
def q11EdgeS000G028082P02LogP5 : Rat := ((106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049 : Rat) / 1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401)
def q11EdgeS000G028082P02LogP6 : Rat := ((67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241 : Rat) / 433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681)
theorem q11EdgeS000G028082P02LogH6_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 6 0 = q11EdgeS000G028082P02LogH6 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P02LogH5_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 5 1 = q11EdgeS000G028082P02LogH5 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (638793427431559124209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 275080792276280299607281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH6)) = q11EdgeS000G028082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 5 0 q11EdgeS000G028082P02LogH6 q11EdgeS000G028082P02LogH5 q11EdgeS000G028082P02LogH6_exact hBridge32
theorem q11EdgeS000G028082P02LogH4_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 4 2 = q11EdgeS000G028082P02LogH4 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH4 = N3.frac (3031637855885967327797972) (27232998435351749661120819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3025888715039083295680091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (638793427431559124209 : Int) * (1 : Int) * (3025888715039083295680091 : Int) = (638793427431559124209 : Int) * 275080792276280299607281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH5) = N3.frac (638793427431559124209) (3025888715039083295680091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3025888715039083295680091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27232998435351749661120819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3025888715039083295680091 + (638793427431559124209 : Int) * 9) * (27232998435351749661120819 : Int) = (3031637855885967327797972 : Int) * 9 * 3025888715039083295680091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH5)) = N3.frac (3031637855885967327797972) (27232998435351749661120819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27232998435351749661120819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27232998435351749661120819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3031637855885967327797972 : Int) * 27232998435351749661120819 = (3031637855885967327797972 : Int) * 27232998435351749661120819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH5)) = q11EdgeS000G028082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 4 1 q11EdgeS000G028082P02LogH5 q11EdgeS000G028082P02LogH4 q11EdgeS000G028082P02LogH5_exact hBridge32
theorem q11EdgeS000G028082P02LogH3_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 3 3 = q11EdgeS000G028082P02LogH3 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH3 = N3.frac (7504830918012109683470216270168113708117637212175) (52438923499586827436033098113025717040799951581973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P02LogH4 = N3.frac (3031637855885967327797972) (27232998435351749661120819) := rfl
  have hInt19 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27232998435351749661120819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7491274785655261062290442587575102434399993083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (638793427431559124209 : Int) * (3031637855885967327797972 : Int) * (7491274785655261062290442587575102434399993083139 : Int) = (1936590336692660168539097513287324816806304148 : Int) * 275080792276280299607281 * 27232998435351749661120819 := rfl
  have hBridge23 : ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH4) = N3.frac (1936590336692660168539097513287324816806304148) (7491274785655261062290442587575102434399993083139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7491274785655261062290442587575102434399993083139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52438923499586827436033098113025717040799951581973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7491274785655261062290442587575102434399993083139 + (1936590336692660168539097513287324816806304148 : Int) * 7) * (52438923499586827436033098113025717040799951581973 : Int) = (7504830918012109683470216270168113708117637212175 : Int) * 7 * 7491274785655261062290442587575102434399993083139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH4)) = N3.frac (7504830918012109683470216270168113708117637212175) (52438923499586827436033098113025717040799951581973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52438923499586827436033098113025717040799951581973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52438923499586827436033098113025717040799951581973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7504830918012109683470216270168113708117637212175 : Int) * 52438923499586827436033098113025717040799951581973 = (7504830918012109683470216270168113708117637212175 : Int) * 52438923499586827436033098113025717040799951581973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH4)) = q11EdgeS000G028082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 3 2 q11EdgeS000G028082P02LogH4 q11EdgeS000G028082P02LogH3 q11EdgeS000G028082P02LogH4_exact hBridge32
theorem q11EdgeS000G028082P02LogH2_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 2 4 = q11EdgeS000G028082P02LogH2 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH2 = N3.frac (14448910805703654108573039710595569142491962333023665901837847003139368288) (72124703111907988297102254646930178163479218743143810275615294232895727065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P02LogH3 = N3.frac (7504830918012109683470216270168113708117637212175) (52438923499586827436033098113025717040799951581973) := rfl
  have hInt19 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52438923499586827436033098113025717040799951581973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14424940622381597659420450929386035632695843748628762055123058846579145413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (638793427431559124209 : Int) * (7504830918012109683470216270168113708117637212175 : Int) * (14424940622381597659420450929386035632695843748628762055123058846579145413 : Int) = (4794036664411289830517756241906701959223716878980769342957631312044575 : Int) * 275080792276280299607281 * 52438923499586827436033098113025717040799951581973 := rfl
  have hBridge23 : ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH3) = N3.frac (4794036664411289830517756241906701959223716878980769342957631312044575) (14424940622381597659420450929386035632695843748628762055123058846579145413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14424940622381597659420450929386035632695843748628762055123058846579145413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72124703111907988297102254646930178163479218743143810275615294232895727065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14424940622381597659420450929386035632695843748628762055123058846579145413 + (4794036664411289830517756241906701959223716878980769342957631312044575 : Int) * 5) * (72124703111907988297102254646930178163479218743143810275615294232895727065 : Int) = (14448910805703654108573039710595569142491962333023665901837847003139368288 : Int) * 5 * 14424940622381597659420450929386035632695843748628762055123058846579145413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH3)) = N3.frac (14448910805703654108573039710595569142491962333023665901837847003139368288) (72124703111907988297102254646930178163479218743143810275615294232895727065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72124703111907988297102254646930178163479218743143810275615294232895727065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72124703111907988297102254646930178163479218743143810275615294232895727065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14448910805703654108573039710595569142491962333023665901837847003139368288 : Int) * 72124703111907988297102254646930178163479218743143810275615294232895727065 = (14448910805703654108573039710595569142491962333023665901837847003139368288 : Int) * 72124703111907988297102254646930178163479218743143810275615294232895727065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH3)) = q11EdgeS000G028082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 2 3 q11EdgeS000G028082P02LogH3 q11EdgeS000G028082P02LogH2 q11EdgeS000G028082P02LogH3_exact hBridge32
theorem q11EdgeS000G028082P02LogH1_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 1 5 = q11EdgeS000G028082P02LogH1 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH1 = N3.frac (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947) (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P02LogH2 = N3.frac (14448910805703654108573039710595569142491962333023665901837847003139368288) (72124703111907988297102254646930178163479218743143810275615294232895727065) := rfl
  have hInt19 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72124703111907988297102254646930178163479218743143810275615294232895727065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (638793427431559124209 : Int) * (14448910805703654108573039710595569142491962333023665901837847003139368288 : Int) * (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) = (9229869256228327647521427645625277439761494575596839205799553540904834243511604027938787684192 : Int) * 275080792276280299607281 * 72124703111907988297102254646930178163479218743143810275615294232895727065 := rfl
  have hBridge23 : ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH2) = N3.frac (9229869256228327647521427645625277439761494575596839205799553540904834243511604027938787684192) (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 + (9229869256228327647521427645625277439761494575596839205799553540904834243511604027938787684192 : Int) * 3) * (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) = (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947 : Int) * 3 * 19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH2)) = N3.frac (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947) (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947 : Int) * 19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 = (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947 : Int) * 19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH2)) = q11EdgeS000G028082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 1 4 q11EdgeS000G028082P02LogH2 q11EdgeS000G028082P02LogH1 q11EdgeS000G028082P02LogH2_exact hBridge32
theorem q11EdgeS000G028082P02LogH0_exact : hsum (q11EdgeS000G028082P02LogY ^ 2) 0 6 = q11EdgeS000G028082P02LogH0 := by
  have hBridge1 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt2 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge6 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge8 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P02LogH0 = N3.frac (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388) (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P02LogH1 = N3.frac (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947) (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265) := rfl
  have hInt19 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (638793427431559124209 : Int) * (6622603360827944539893438364638205466236938936834583126023130542007361901603302966157186275270947 : Int) * (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) = (4230475499383045156386955470530550607736612163600909773654032704767401862139587283357248302474180862852973681502055923 : Int) * 275080792276280299607281 * 19840120474715148636737750810977740566391532326776958860451992965399371202079374086387742462760265 := rfl
  have hBridge23 : ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH1) = N3.frac (4230475499383045156386955470530550607736612163600909773654032704767401862139587283357248302474180862852973681502055923) (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 + (4230475499383045156386955470530550607736612163600909773654032704767401862139587283357248302474180862852973681502055923 : Int) * 1) * (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) = (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388 : Int) * 1 * 5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH1)) = N3.frac (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388) (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388 : Int) * 5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 = (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388 : Int) * 5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P02LogY ^ 2) * q11EdgeS000G028082P02LogH1)) = q11EdgeS000G028082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 0 5 q11EdgeS000G028082P02LogH1 q11EdgeS000G028082P02LogH0 q11EdgeS000G028082P02LogH1_exact hBridge32
theorem q11EdgeS000G028082P02LogP0_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P02LogP0 := by
  have hBridge1 : q11EdgeS000G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P02LogP1_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P02LogP1 := by
  have hBridge1 : q11EdgeS000G028082P02LogP1 = N3.frac (638793427431559124209) (275080792276280299607281) := rfl
  have hBridge2 : q11EdgeS000G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt4 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge8 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge10 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (638793427431559124209 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 1 * 275080792276280299607281 := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogP0 * (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (638793427431559124209 : Int) * 275080792276280299607281 = (638793427431559124209 : Int) * 275080792276280299607281 := rfl
  have hBridge19 : (q11EdgeS000G028082P02LogP0 * (q11EdgeS000G028082P02LogY ^ 2)) = q11EdgeS000G028082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 0 q11EdgeS000G028082P02LogP0 q11EdgeS000G028082P02LogP1 q11EdgeS000G028082P02LogP0_exact hBridge19
theorem q11EdgeS000G028082P02LogP2_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P02LogP2 := by
  have hBridge1 : q11EdgeS000G028082P02LogP2 = N3.frac (408057042929758592999414826174039089875681) (75669442279346071336267096844192953882828212961) := rfl
  have hBridge2 : q11EdgeS000G028082P02LogP1 = N3.frac (638793427431559124209) (275080792276280299607281) := rfl
  have hBridge3 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt4 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge8 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge10 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge9.trans hBridge8
  have hInt11 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75669442279346071336267096844192953882828212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (638793427431559124209 : Int) * (638793427431559124209 : Int) * (75669442279346071336267096844192953882828212961 : Int) = (408057042929758592999414826174039089875681 : Int) * 275080792276280299607281 * 275080792276280299607281 := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogP1 * (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (408057042929758592999414826174039089875681) (75669442279346071336267096844192953882828212961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75669442279346071336267096844192953882828212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75669442279346071336267096844192953882828212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408057042929758592999414826174039089875681 : Int) * 75669442279346071336267096844192953882828212961 = (408057042929758592999414826174039089875681 : Int) * 75669442279346071336267096844192953882828212961 := rfl
  have hBridge19 : (q11EdgeS000G028082P02LogP1 * (q11EdgeS000G028082P02LogY ^ 2)) = q11EdgeS000G028082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 1 q11EdgeS000G028082P02LogP1 q11EdgeS000G028082P02LogP2 q11EdgeS000G028082P02LogP1_exact hBridge19
theorem q11EdgeS000G028082P02LogP3_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P02LogP3 := by
  have hBridge1 : q11EdgeS000G028082P02LogP3 = N3.frac (260664157040687351978875339704943269486805549787667331047461329) (20815210133306778729322440013544062962043064572335875981418555334169041) := rfl
  have hBridge2 : q11EdgeS000G028082P02LogP2 = N3.frac (408057042929758592999414826174039089875681) (75669442279346071336267096844192953882828212961) := rfl
  have hBridge3 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt4 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge8 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge10 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge9.trans hBridge8
  have hInt11 : (75669442279346071336267096844192953882828212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20815210133306778729322440013544062962043064572335875981418555334169041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408057042929758592999414826174039089875681 : Int) * (638793427431559124209 : Int) * (20815210133306778729322440013544062962043064572335875981418555334169041 : Int) = (260664157040687351978875339704943269486805549787667331047461329 : Int) * 75669442279346071336267096844192953882828212961 * 275080792276280299607281 := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogP2 * (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (260664157040687351978875339704943269486805549787667331047461329) (20815210133306778729322440013544062962043064572335875981418555334169041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20815210133306778729322440013544062962043064572335875981418555334169041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20815210133306778729322440013544062962043064572335875981418555334169041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260664157040687351978875339704943269486805549787667331047461329 : Int) * 20815210133306778729322440013544062962043064572335875981418555334169041 = (260664157040687351978875339704943269486805549787667331047461329 : Int) * 20815210133306778729322440013544062962043064572335875981418555334169041 := rfl
  have hBridge19 : (q11EdgeS000G028082P02LogP2 * (q11EdgeS000G028082P02LogY ^ 2)) = q11EdgeS000G028082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 2 q11EdgeS000G028082P02LogP2 q11EdgeS000G028082P02LogP3 q11EdgeS000G028082P02LogP2_exact hBridge19
theorem q11EdgeS000G028082P02LogP4_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P02LogP4 := by
  have hBridge1 : q11EdgeS000G028082P02LogP4 = N3.frac (166510550284578847331297284655296644627913730279238012683197781297767368756035213761) (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521) := rfl
  have hBridge2 : q11EdgeS000G028082P02LogP3 = N3.frac (260664157040687351978875339704943269486805549787667331047461329) (20815210133306778729322440013544062962043064572335875981418555334169041) := rfl
  have hBridge3 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt4 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge8 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge10 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge9.trans hBridge8
  have hInt11 : (20815210133306778729322440013544062962043064572335875981418555334169041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260664157040687351978875339704943269486805549787667331047461329 : Int) * (638793427431559124209 : Int) * (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 : Int) = (166510550284578847331297284655296644627913730279238012683197781297767368756035213761 : Int) * 20815210133306778729322440013544062962043064572335875981418555334169041 * 275080792276280299607281 := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogP3 * (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (166510550284578847331297284655296644627913730279238012683197781297767368756035213761) (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166510550284578847331297284655296644627913730279238012683197781297767368756035213761 : Int) * 5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 = (166510550284578847331297284655296644627913730279238012683197781297767368756035213761 : Int) * 5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 := rfl
  have hBridge19 : (q11EdgeS000G028082P02LogP3 * (q11EdgeS000G028082P02LogY ^ 2)) = q11EdgeS000G028082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 3 q11EdgeS000G028082P02LogP3 q11EdgeS000G028082P02LogP4 q11EdgeS000G028082P02LogP3_exact hBridge19
theorem q11EdgeS000G028082P02LogP5_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P02LogP5 := by
  have hBridge1 : q11EdgeS000G028082P02LogP5 = N3.frac (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049) (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401) := rfl
  have hBridge2 : q11EdgeS000G028082P02LogP4 = N3.frac (166510550284578847331297284655296644627913730279238012683197781297767368756035213761) (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521) := rfl
  have hBridge3 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt4 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge8 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge10 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge9.trans hBridge8
  have hInt11 : (5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166510550284578847331297284655296644627913730279238012683197781297767368756035213761 : Int) * (638793427431559124209 : Int) * (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 : Int) = (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049 : Int) * 5725864494867286763849278733326909254369850599358429685556130725944984473904581265912768387521 * 275080792276280299607281 := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogP4 * (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049) (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049 : Int) * 1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 = (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049 : Int) * 1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 := rfl
  have hBridge19 : (q11EdgeS000G028082P02LogP4 * (q11EdgeS000G028082P02LogY ^ 2)) = q11EdgeS000G028082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 4 q11EdgeS000G028082P02LogP4 q11EdgeS000G028082P02LogP5 q11EdgeS000G028082P02LogP4_exact hBridge19
theorem q11EdgeS000G028082P02LogP6_exact : (q11EdgeS000G028082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P02LogP6 := by
  have hBridge1 : q11EdgeS000G028082P02LogP6 = N3.frac (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241) (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681) := rfl
  have hBridge2 : q11EdgeS000G028082P02LogP5 = N3.frac (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049) (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401) := rfl
  have hBridge3 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hInt4 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge8 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge10 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge9.trans hBridge8
  have hInt11 : (1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106365845119801094390840699893452830365125746034146871184683577803419793602836866238439655580861265040049 : Int) * (638793427431559124209 : Int) * (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 : Int) = (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241 : Int) * 1575075341714716736043403231334844885219241555789859688858144804073391593630755538438958456865265770398821647921140401 * 275080792276280299607281 := rfl
  have hBridge15 : (q11EdgeS000G028082P02LogP5 * (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241) (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241 : Int) * 433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 = (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241 : Int) * 433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 := rfl
  have hBridge19 : (q11EdgeS000G028082P02LogP5 * (q11EdgeS000G028082P02LogY ^ 2)) = q11EdgeS000G028082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02LogY ^ 2) 5 q11EdgeS000G028082P02LogP5 q11EdgeS000G028082P02LogP6 q11EdgeS000G028082P02LogP5_exact hBridge19
def q11EdgeS000G028082P02LogPositive : QI := ⟨((1418195366035 : Rat) / 1099511627776), ((1418195366037 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P02LogPositive_exact : logPos q11EdgeS000G028082P02LogArgument q11EdgeS000G028082P02LogK = q11EdgeS000G028082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P02LogArgument q11EdgeS000G028082P02LogK q11EdgeS000G028082P02LogDown q11EdgeS000G028082P02LogUp q11EdgeS000G028082P02LogY q11EdgeS000G028082P02LogH0 q11EdgeS000G028082P02LogP6 q11EdgeS000G028082P02LogPositive
    q11EdgeS000G028082P02LogDown_exact q11EdgeS000G028082P02LogUp_exact q11EdgeS000G028082P02LogY_exact q11EdgeS000G028082P02LogH0_exact q11EdgeS000G028082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02LogDown = N3.frac (249603543897) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G028082P02LogUp = N3.frac (998414175589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P02LogY = N3.frac (-25274363047) (524481450841) := rfl
  have hBridge7 : q11EdgeS000G028082P02LogH0 = N3.frac (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388) (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465) := rfl
  have hBridge8 : q11EdgeS000G028082P02LogP6 = N3.frac (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241) (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (249603543897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249603543896 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (524481450841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524481450840 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25274363047 : Int) * 1 < (0 : Int) * 524481450841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25274363046 rfl
  have hBridge16 : q11EdgeS000G028082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082P02LogY) = N3.frac (25274363047) (524481450841) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25274363047) (524481450841))
  have hInt18 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25274363047 : Int) * (5461866534540876535546779152045768077892408602975464731667125778819069273792707527974348301340620075294769983728253545388 : Int) * (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) = (-138045197708245879021012896940335555160616109636867980061699374488885779752479532683113587471310588591096492109106162697401204477236 : Int) * 524481450841 * 5457636059041493490390392196575237527284671990811863821893471746114301871930567940690991053038145894431917010046751489465 := rfl
  have hBridge22 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0) = N3.frac (-138045197708245879021012896940335555160616109636867980061699374488885779752479532683113587471310588591096492109106162697401204477236) (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-138045197708245879021012896940335555160616109636867980061699374488885779752479532683113587471310588591096492109106162697401204477236 : Int) * (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) = (-276090395416491758042025793880671110321232219273735960123398748977771559504959065366227174942621177182192984218212325394802408954472 : Int) * 1 * 2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) = N3.frac (-276090395416491758042025793880671110321232219273735960123398748977771559504959065366227174942621177182192984218212325394802408954472) (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227243637433490065834616268106610990508039332897163420949298649885725425753730036961644296675815692128179444809013792486668347650969785471856784182441721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25274363047 : Int) * (67945802765732117609927105075608223169039439680510247520045751312607245406817396798809285492957141039660279680538375750446241 : Int) * (227243637433490065834616268106610990508039332897163420949298649885725425753730036961644296675815692128179444809013792486668347650969785471856784182441721 : Int) = (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * 524481450841 * 433272972893717205119456748377178764135189132541235463107645895602590382466246471267060092097095435261861375180739711499169799580457962859681 := rfl
  have hBridge32 : ((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) = N3.frac (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327) (227243637433490065834616268106610990508039332897163420949298649885725425753730036961644296675815692128179444809013792486668347650969785471856784182441721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (524481450841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25274363047 : Int) * (-25274363047 : Int) * (275080792276280299607281 : Int) = (638793427431559124209 : Int) * 524481450841 * 524481450841 := rfl
  have hBridge37 : (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) = N3.frac (638793427431559124209) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082P02LogY ^ 2) = (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogY) := pow_two q11EdgeS000G028082P02LogY
  have hBridge39 : (q11EdgeS000G028082P02LogY ^ 2) = N3.frac (638793427431559124209) (275080792276280299607281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 275080792276280299607281 - (638793427431559124209 : Int) * 1) * (275080792276280299607281 : Int) = (274441998848848740483072 : Int) * 1 * 275080792276280299607281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2)) = N3.frac (274441998848848740483072) (275080792276280299607281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (227243637433490065834616268106610990508039332897163420949298649885725425753730036961644296675815692128179444809013792486668347650969785471856784182441721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (275080792276280299607281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (226715931588174777736167019189688982422228779432298433335992057998059603911672809816992919593866692368867710026203515661792524925137049086162366315364352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (274441998848848740483072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * 275080792276280299607281 * (226715931588174777736167019189688982422228779432298433335992057998059603911672809816992919593866692368867710026203515661792524925137049086162366315364352 : Int) = (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * 227243637433490065834616268106610990508039332897163420949298649885725425753730036961644296675815692128179444809013792486668347650969785471856784182441721 * (274441998848848740483072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))) = N3.frac (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327) (226715931588174777736167019189688982422228779432298433335992057998059603911672809816992919593866692368867710026203515661792524925137049086162366315364352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (226715931588174777736167019189688982422228779432298433335992057998059603911672809816992919593866692368867710026203515661792524925137049086162366315364352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * (113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 : Int) = (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * 1 * 226715931588174777736167019189688982422228779432298433335992057998059603911672809816992919593866692368867710026203515661792524925137049086162366315364352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2)))) = N3.frac (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327) (113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G028082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G028082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998414175589 : Int) * 274877906944 - (249603543897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G028082P02LogUp - q11EdgeS000G028082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998414175588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (249603543897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (998414175588 : Int) = (1 : Int) * 1099511627776 * (249603543897 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082P02LogUp - q11EdgeS000G028082P02LogDown) / q11EdgeS000G028082P02LogDown) = N3.frac (1) (998414175588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-276090395416491758042025793880671110321232219273735960123398748977771559504959065366227174942621177182192984218212325394802408954472 : Int) * 113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 - (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * 2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065) * (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) = (-12628466663511839422857765775410870697620230332661056470686870084508029808449395604897645823048915810720315356326498433228502101961902707704046531099507349 : Int) * 2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 * 113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) = N3.frac (-12628466663511839422857765775410870697620230332661056470686870084508029808449395604897645823048915810720315356326498433228502101961902707704046531099507349) (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12628466663511839422857765775410870697620230332661056470686870084508029808449395604897645823048915810720315356326498433228502101961902707704046531099507349 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280) * (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 : Int) = (16105356785197209756819212404717010905682749431694573201766685350236065102508610936610406949063349751753551862739273248349446672305226983939323702881412302858554608860027 : Int) * 130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogK : Rat) * L2.lo)) = N3.frac (16105356785197209756819212404717010905682749431694573201766685350236065102508610936610406949063349751753551862739273248349446672305226983939323702881412302858554608860027) (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-276090395416491758042025793880671110321232219273735960123398748977771559504959065366227174942621177182192984218212325394802408954472 : Int) * 113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 + (1717286886620970231221399584886638616712899648746673686025467728724712308534526095528561498863669144247556934191484089132479367290456327 : Int) * 2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065) * (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) = (-12628466663511835455925057680969636576187189244525851863888681479691815089618942250812213108293635139743252981250775221371984119633656811676708090145391979 : Int) * 2862428878408240041659409990746785449724454088961802158782007281148470650009986447150732627555597139628279456926226994433580926890065 * 113357965794087388868083509594844491211114389716149216667996028999029801955836404908496459796933346184433855013101757830896262462568524543081183157682176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) = N3.frac (-12628466663511835455925057680969636576187189244525851863888681479691815089618942250812213108293635139743252981250775221371984119633656811676708090145391979) (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998414175588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12628466663511835455925057680969636576187189244525851863888681479691815089618942250812213108293635139743252981250775221371984119633656811676708090145391979 : Int) * 998414175588 + (1 : Int) * 130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280) * (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) = (-12628466663380699046112904598133958245724116112539769916970874387796445271317432290681986400411868430220144307795259425486685072958834367674977997747373419 : Int) * 130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 * 998414175588 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogUp - q11EdgeS000G028082P02LogDown) / q11EdgeS000G028082P02LogDown)) = N3.frac (-12628466663380699046112904598133958245724116112539769916970874387796445271317432290681986400411868430220144307795259425486685072958834367674977997747373419) (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12628466663380699046112904598133958245724116112539769916970874387796445271317432290681986400411868430220144307795259425486685072958834367674977997747373419 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280) * (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 : Int) = (16105356785209716277758726381601972445922215824906450769860335208420487521831104884707961944138101555708515343751823129085593526141604452107433491741796978999770651673733 : Int) * 130928450492170934142636453582045387348837120122152345251535413493879421258991047669313411065458014843021102540132530294685183144266645847258766547122913280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogUp - q11EdgeS000G028082P02LogDown) / q11EdgeS000G028082P02LogDown)) + ((q11EdgeS000G028082P02LogK : Rat) * L2.hi)) = N3.frac (16105356785209716277758726381601972445922215824906450769860335208420487521831104884707961944138101555708515343751823129085593526141604452107433491741796978999770651673733) (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418195366035 : Int) * 12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 ≤ (16105356785197209756819212404717010905682749431694573201766685350236065102508610936610406949063349751753551862739273248349446672305226983939323702881412302858554608860027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5422293770857341320908386947271390146197694592491765613500012307664822737877786920124877658780977249246512077643060458251327368653259277445654781322075874275278509309952 rfl
  have hInt115 : (16105356785197209756819212404717010905682749431694573201766685350236065102508610936610406949063349751753551862739273248349446672305226983939323702881412302858554608860027 : Int) * 1099511627776 < ((1418195366035 : Int)+1) * 12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7064016281267724877692043882925504246658628661345089822017815059534066160875479192137219801532630428501319509207347170254873721612648567790052172405924125724721490690047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogK : Rat) * L2.lo))) = N3.frac (1418195366035) 1099511627776 := root129_rdn_cert (1418195366035 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418195366037 : Int)-1) * 12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 < (16105356785209716277758726381601972445922215824906450769860335208420487521831104884707961944138101555708515343751823129085593526141604452107433491741796978999770651673733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6687048914751916685395257120926314591380553090524146959328035216129289803776071888182798964181701174242668543388145253561666667075370195171175093149117552458469692407807 rfl
  have hInt119 : (16105356785209716277758726381601972445922215824906450769860335208420487521831104884707961944138101555708515343751823129085593526141604452107433491741796978999770651673733 : Int) * 1099511627776 ≤ (1418195366037 : Int) * 12486310052125066198600430830196894392856323253836855435517827367198888898753266112262097460313607677747831586850407628506201090265907845235706953728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5799261137373149513205173709270579801475770163312708476189792151069599094977194224079298496131906503505163043462262374944534423190537650064531860578882447541530307592192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogUp - q11EdgeS000G028082P02LogDown) / q11EdgeS000G028082P02LogDown)) + ((q11EdgeS000G028082P02LogK : Rat) * L2.hi))) = N3.frac (1418195366037) 1099511627776 := root129_rup_cert (1418195366037 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082P02LogPositive.lo = N3.frac (1418195366035) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G028082P02LogPositive.hi = N3.frac (1418195366037) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418195366035 : Int) * 1099511627776 = (1418195366035 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogK : Rat) * L2.lo))) = q11EdgeS000G028082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418195366037 : Int) * 1099511627776 = (1418195366037 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082P02LogY * q11EdgeS000G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P02LogY) * q11EdgeS000G028082P02LogP6) / ((1 : Rat) - (q11EdgeS000G028082P02LogY ^ 2))))) + ((q11EdgeS000G028082P02LogUp - q11EdgeS000G028082P02LogDown) / q11EdgeS000G028082P02LogDown)) + ((q11EdgeS000G028082P02LogK : Rat) * L2.hi))) = q11EdgeS000G028082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082P02LogValue : QI := ⟨((1418195366035 : Rat) / 1099511627776), ((1418195366037 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G028082P02LogValue_exact : logI q11EdgeS000G028082P02LogArgument = q11EdgeS000G028082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P02LogArgument q11EdgeS000G028082P02LogK q11EdgeS000G028082P02LogPositive q11EdgeS000G028082P02LogValue q11EdgeS000G028082P02LogK_exact q11EdgeS000G028082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02LogArgument = N3.frac (90892066855372314060995526135533331660588761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (90892066855372314060995526135533331660588761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90892066855372314060995526135533331660588760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P02LogPositive.lo = N3.frac (1418195366035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P02LogPositive.hi = N3.frac (1418195366037) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G028082P02LogValue.lo = N3.frac (1418195366035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P02LogValue.hi = N3.frac (1418195366037) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418195366035 : Int) * 1099511627776 = (1418195366035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P02LogPositive.lo = q11EdgeS000G028082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418195366037 : Int) * 1099511627776 = (1418195366037 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G028082P02LogPositive.hi = q11EdgeS000G028082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P02AtanMagnitude : Rat := ((9530446093376294468069 : Rat) / 250328018050000000000)
def q11EdgeS000G028082P02AtanReduced : Rat := ((250328018050000000000 : Rat) / 9530446093376294468069)
def q11EdgeS000G028082P02AtanRatio : Rat := ((250328018050000000000 : Rat) / 9530446093376294468069)
def q11EdgeS000G028082P02AtanDown : Rat := ((7219981203 : Rat) / 274877906944)
def q11EdgeS000G028082P02AtanUp : Rat := ((28879924813 : Rat) / 1099511627776)
def q11EdgeS000G028082P02AtanIndex : Nat := 0
theorem q11EdgeS000G028082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P02AtanArgument = q11EdgeS000G028082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P02AtanArgument = N3.frac (9530446093376294468069) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (9530446093376294468069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530446093376294468069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P02AtanMagnitude = N3.frac (9530446093376294468069) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530446093376294468069 : Int) * 250328018050000000000 = (9530446093376294468069 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082P02AtanArgument = q11EdgeS000G028082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P02AtanMagnitude = q11EdgeS000G028082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P02AtanMagnitude = N3.frac (9530446093376294468069) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (9530446093376294468069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9280118075326294468068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (9530446093376294468069 : Int) = (250328018050000000000 : Int) * 1 * (9530446093376294468069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P02AtanMagnitude) = N3.frac (250328018050000000000) (9530446093376294468069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P02AtanReduced = N3.frac (250328018050000000000) (9530446093376294468069) := rfl
  have hInt14 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 9530446093376294468069 = (250328018050000000000 : Int) * 9530446093376294468069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P02AtanMagnitude) = q11EdgeS000G028082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P02AtanIndex_exact : atIdx q11EdgeS000G028082P02AtanReduced = q11EdgeS000G028082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P02AtanReduced = N3.frac (250328018050000000000) (9530446093376294468069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9530446093376294468069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530446093376294468068 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 9530446093376294468069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7527821948976294468068 rfl
  have hBridge13 : q11EdgeS000G028082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P02AtanIndex]
theorem q11EdgeS000G028082P02AtanRatio_exact : (q11EdgeS000G028082P02AtanReduced - (q11EdgeS000G028082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P02AtanReduced * ((q11EdgeS000G028082P02AtanIndex : Rat) / 4)) = q11EdgeS000G028082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P02AtanReduced = N3.frac (250328018050000000000) (9530446093376294468069) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 9530446093376294468069) * (9530446093376294468069 : Int) = (250328018050000000000 : Int) * 9530446093376294468069 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P02AtanReduced - ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (9530446093376294468069) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9530446093376294468069 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P02AtanReduced * ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P02AtanReduced * ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (9530446093376294468069 : Int) = (250328018050000000000 : Int) * 9530446093376294468069 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P02AtanReduced - ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P02AtanReduced * ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (9530446093376294468069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P02AtanRatio = N3.frac (250328018050000000000) (9530446093376294468069) := rfl
  have hInt35 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9530446093376294468069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 9530446093376294468069 = (250328018050000000000 : Int) * 9530446093376294468069 := rfl
  have hBridge38 : ((q11EdgeS000G028082P02AtanReduced - ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P02AtanReduced * ((q11EdgeS000G028082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P02AtanDown_exact : rdn q11EdgeS000G028082P02AtanRatio = q11EdgeS000G028082P02AtanDown := by
  have hBridge1 : q11EdgeS000G028082P02AtanRatio = N3.frac (250328018050000000000) (9530446093376294468069) := rfl
  have hInt2 : 0 < (9530446093376294468069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28879924812 : Int) * 9530446093376294468069 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2568893895795745171972 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((28879924812 : Int)+1) * 9530446093376294468069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6961552197580549296096 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P02AtanRatio) = N3.frac (28879924812) 1099511627776 := root129_rdn_cert (28879924812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28879924812 : Int) * 274877906944 = (7219981203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P02AtanRatio) = q11EdgeS000G028082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P02AtanUp_exact : rup q11EdgeS000G028082P02AtanRatio = q11EdgeS000G028082P02AtanUp := by
  have hBridge1 : q11EdgeS000G028082P02AtanRatio = N3.frac (250328018050000000000) (9530446093376294468069) := rfl
  have hInt2 : 0 < (9530446093376294468069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28879924813 : Int)-1) * 9530446093376294468069 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2568893895795745171971 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (28879924813 : Int) * 9530446093376294468069 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6961552197580549296097 rfl
  have hBridge5 : (rup q11EdgeS000G028082P02AtanRatio) = N3.frac (28879924813) 1099511627776 := root129_rup_cert (28879924813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P02AtanUp = N3.frac (28879924813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28879924813 : Int) * 1099511627776 = (28879924813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P02AtanRatio) = q11EdgeS000G028082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P02AtanH0 : Rat := ((947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G028082P02AtanH1 : Rat := ((12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G028082P02AtanH2 : Rat := ((33198295126686805641989776079048308172791110956003595100710159011331317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G028082P02AtanH3 : Rat := ((62765219819045006968974093853962124999958348151 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G028082P02AtanH4 : Rat := ((830667347827912497665615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G028082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P02AtanP1 : Rat := ((52128128571673327209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G028082P02AtanP2 : Rat := ((2717341788384905076683662546208379729681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G028082P02AtanP3 : Rat := ((141649942118109066435268852256940988584537714671649282190329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G028082P02AtanP4 : Rat := ((7383946394902874242719873305461878535549424719723574470612430567393926632361761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G028082P02AtanP5 : Rat := ((384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G028082P02AtanP6 : Rat := ((20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G028082P02AtanH6_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 6 0 = q11EdgeS000G028082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P02AtanH5_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 5 1 = q11EdgeS000G028082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-52128128571673327209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH6)) = q11EdgeS000G028082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P02AtanDown ^ 2) 5 0 q11EdgeS000G028082P02AtanH6 q11EdgeS000G028082P02AtanH5 q11EdgeS000G028082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b92cbd294ddb2330 : q11EdgeS000G028082P02AtanH4 = N3.frac (830667347827912497665615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanH4_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 4 2 = q11EdgeS000G028082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH4 = N3.frac (830667347827912497665615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b92cbd294ddb2330
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52128128571673327209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-52128128571673327209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH5) = N3.frac (-52128128571673327209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-52128128571673327209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830667347827912497665615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH5)) = N3.frac (830667347827912497665615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830667347827912497665615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830667347827912497665615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH5)) = q11EdgeS000G028082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P02AtanDown ^ 2) 4 1 q11EdgeS000G028082P02AtanH5 q11EdgeS000G028082P02AtanH4 q11EdgeS000G028082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2af606b64d430078 : q11EdgeS000G028082P02AtanH3 = N3.frac (62765219819045006968974093853962124999958348151) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanH3_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 3 3 = q11EdgeS000G028082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH3 = N3.frac (62765219819045006968974093853962124999958348151) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2af606b64d430078
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P02AtanH4 = N3.frac (830667347827912497665615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b92cbd294ddb2330
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52128128571673327209 : Int) * (830667347827912497665615 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4811237145318256798641257402237285840357615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH4) = N3.frac (-4811237145318256798641257402237285840357615) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4811237145318256798641257402237285840357615 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62765219819045006968974093853962124999958348151 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH4)) = N3.frac (62765219819045006968974093853962124999958348151) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62765219819045006968974093853962124999958348151 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62765219819045006968974093853962124999958348151 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH4)) = q11EdgeS000G028082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P02AtanDown ^ 2) 3 2 q11EdgeS000G028082P02AtanH4 q11EdgeS000G028082P02AtanH3 q11EdgeS000G028082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_412e1ef023673b94 : q11EdgeS000G028082P02AtanH2 = N3.frac (33198295126686805641989776079048308172791110956003595100710159011331317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanH2_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 2 4 = q11EdgeS000G028082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH2 = N3.frac (33198295126686805641989776079048308172791110956003595100710159011331317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_412e1ef023673b94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P02AtanH3 = N3.frac (62765219819045006968974093853962124999958348151) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2af606b64d430078
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-52128128571673327209 : Int) * (62765219819045006968974093853962124999958348151 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-3271833448556517007997301631975363425970194513278039201897763140559 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH3) = N3.frac (-3271833448556517007997301631975363425970194513278039201897763140559) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-3271833448556517007997301631975363425970194513278039201897763140559 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33198295126686805641989776079048308172791110956003595100710159011331317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH3)) = N3.frac (33198295126686805641989776079048308172791110956003595100710159011331317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33198295126686805641989776079048308172791110956003595100710159011331317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33198295126686805641989776079048308172791110956003595100710159011331317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH3)) = q11EdgeS000G028082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P02AtanDown ^ 2) 2 3 q11EdgeS000G028082P02AtanH3 q11EdgeS000G028082P02AtanH2 q11EdgeS000G028082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad3d8d0ac6229220 : q11EdgeS000G028082P02AtanH1 = N3.frac (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanH1_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 1 5 = q11EdgeS000G028082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH1 = N3.frac (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad3d8d0ac6229220
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P02AtanH2 = N3.frac (33198295126686805641989776079048308172791110956003595100710159011331317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_412e1ef023673b94
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-52128128571673327209 : Int) * (33198295126686805641989776079048308172791110956003595100710159011331317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1730564996724285853156141571976176896885125676558639458228060084831660383739803922049904253 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH2) = N3.frac (-1730564996724285853156141571976176896885125676558639458228060084831660383739803922049904253) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1730564996724285853156141571976176896885125676558639458228060084831660383739803922049904253 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH2)) = N3.frac (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH2)) = q11EdgeS000G028082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P02AtanDown ^ 2) 1 4 q11EdgeS000G028082P02AtanH2 q11EdgeS000G028082P02AtanH1 q11EdgeS000G028082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_caa5b845f525b31a : q11EdgeS000G028082P02AtanH0 = N3.frac (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanH0_exact : hsum (-q11EdgeS000G028082P02AtanDown ^ 2) 0 6 = q11EdgeS000G028082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge8 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (-52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P02AtanH0 = N3.frac (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_caa5b845f525b31a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P02AtanH1 = N3.frac (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad3d8d0ac6229220
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-52128128571673327209 : Int) * (12542949919230261433854157015885840941386389927952491385543940987768493825390934698323578123401 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-217946835352564880946544798782172054569199863699176176082059482896552543081717710459220263323911234542231350972603 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH1) = N3.frac (-217946835352564880946544798782172054569199863699176176082059482896552543081717710459220263323911234542231350972603) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-217946835352564880946544798782172054569199863699176176082059482896552543081717710459220263323911234542231350972603 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH1)) = N3.frac (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P02AtanDown ^ 2)) * q11EdgeS000G028082P02AtanH1)) = q11EdgeS000G028082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P02AtanDown ^ 2) 0 5 q11EdgeS000G028082P02AtanH1 q11EdgeS000G028082P02AtanH0 q11EdgeS000G028082P02AtanH1_exact hBridge33
theorem q11EdgeS000G028082P02AtanP0_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4a042b5038b57c2 : q11EdgeS000G028082P02AtanP1 = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanP1_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP1 = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b4a042b5038b57c2
  have hBridge2 : q11EdgeS000G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge10 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52128128571673327209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02AtanP0 * (q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52128128571673327209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (52128128571673327209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P02AtanP0 * (q11EdgeS000G028082P02AtanDown ^ 2)) = q11EdgeS000G028082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02AtanDown ^ 2) 0 q11EdgeS000G028082P02AtanP0 q11EdgeS000G028082P02AtanP1 q11EdgeS000G028082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_443276df3a117615 : q11EdgeS000G028082P02AtanP2 = N3.frac (2717341788384905076683662546208379729681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanP2_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP2 = N3.frac (2717341788384905076683662546208379729681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_443276df3a117615
  have hBridge2 : q11EdgeS000G028082P02AtanP1 = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b4a042b5038b57c2
  have hBridge3 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge10 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52128128571673327209 : Int) * (52128128571673327209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2717341788384905076683662546208379729681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02AtanP1 * (q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (2717341788384905076683662546208379729681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2717341788384905076683662546208379729681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2717341788384905076683662546208379729681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P02AtanP1 * (q11EdgeS000G028082P02AtanDown ^ 2)) = q11EdgeS000G028082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02AtanDown ^ 2) 1 q11EdgeS000G028082P02AtanP1 q11EdgeS000G028082P02AtanP2 q11EdgeS000G028082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_edf001a9b41dc605 : q11EdgeS000G028082P02AtanP3 = N3.frac (141649942118109066435268852256940988584537714671649282190329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanP3_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP3 = N3.frac (141649942118109066435268852256940988584537714671649282190329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_edf001a9b41dc605
  have hBridge2 : q11EdgeS000G028082P02AtanP2 = N3.frac (2717341788384905076683662546208379729681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_443276df3a117615
  have hBridge3 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge10 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2717341788384905076683662546208379729681 : Int) * (52128128571673327209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (141649942118109066435268852256940988584537714671649282190329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02AtanP2 * (q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (141649942118109066435268852256940988584537714671649282190329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141649942118109066435268852256940988584537714671649282190329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (141649942118109066435268852256940988584537714671649282190329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P02AtanP2 * (q11EdgeS000G028082P02AtanDown ^ 2)) = q11EdgeS000G028082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02AtanDown ^ 2) 2 q11EdgeS000G028082P02AtanP2 q11EdgeS000G028082P02AtanP3 q11EdgeS000G028082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13af284f22e9248e : q11EdgeS000G028082P02AtanP4 = N3.frac (7383946394902874242719873305461878535549424719723574470612430567393926632361761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanP4_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP4 = N3.frac (7383946394902874242719873305461878535549424719723574470612430567393926632361761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_13af284f22e9248e
  have hBridge2 : q11EdgeS000G028082P02AtanP3 = N3.frac (141649942118109066435268852256940988584537714671649282190329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_edf001a9b41dc605
  have hBridge3 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge10 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141649942118109066435268852256940988584537714671649282190329 : Int) * (52128128571673327209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7383946394902874242719873305461878535549424719723574470612430567393926632361761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02AtanP3 * (q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (7383946394902874242719873305461878535549424719723574470612430567393926632361761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7383946394902874242719873305461878535549424719723574470612430567393926632361761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7383946394902874242719873305461878535549424719723574470612430567393926632361761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P02AtanP3 * (q11EdgeS000G028082P02AtanDown ^ 2)) = q11EdgeS000G028082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02AtanDown ^ 2) 3 q11EdgeS000G028082P02AtanP3 q11EdgeS000G028082P02AtanP4 q11EdgeS000G028082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b07217ff5151824 : q11EdgeS000G028082P02AtanP5 = N3.frac (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanP5_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP5 = N3.frac (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9b07217ff5151824
  have hBridge2 : q11EdgeS000G028082P02AtanP4 = N3.frac (7383946394902874242719873305461878535549424719723574470612430567393926632361761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_13af284f22e9248e
  have hBridge3 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge10 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7383946394902874242719873305461878535549424719723574470612430567393926632361761 : Int) * (52128128571673327209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02AtanP4 * (q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P02AtanP4 * (q11EdgeS000G028082P02AtanDown ^ 2)) = q11EdgeS000G028082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02AtanDown ^ 2) 4 q11EdgeS000G028082P02AtanP4 q11EdgeS000G028082P02AtanP5 q11EdgeS000G028082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb1b3e2947387996 : q11EdgeS000G028082P02AtanP6 = N3.frac (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanP6_exact : (q11EdgeS000G028082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P02AtanP6 = N3.frac (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fb1b3e2947387996
  have hBridge2 : q11EdgeS000G028082P02AtanP5 = N3.frac (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9b07217ff5151824
  have hBridge3 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7219981203 : Int) * (7219981203 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (52128128571673327209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P02AtanDown ^ 2) = (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanDown) := pow_two q11EdgeS000G028082P02AtanDown
  have hBridge10 : (q11EdgeS000G028082P02AtanDown ^ 2) = N3.frac (52128128571673327209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384911307039840779599431380543876121701905857045074631011865123377722208290944565814892444612455049 : Int) * (52128128571673327209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P02AtanP5 * (q11EdgeS000G028082P02AtanDown ^ 2)) = N3.frac (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P02AtanP5 * (q11EdgeS000G028082P02AtanDown ^ 2)) = q11EdgeS000G028082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P02AtanDown ^ 2) 5 q11EdgeS000G028082P02AtanP5 q11EdgeS000G028082P02AtanP6 q11EdgeS000G028082P02AtanP5_exact hBridge19
def q11EdgeS000G028082P02AtanSeries : QI := ⟨((6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Rat) / (5005 * 2 ^ 494)), ((6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G028082P02AtanShifted : QI := ⟨((6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Rat) / (5005 * 2 ^ 494)), ((6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G028082P02AtanPositive : QI := ⟨((7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G028082P02AtanValue : QI := ⟨((849117770067 : Rat) / 549755813888), ((212279442517 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4c0511f333040034 : q11EdgeS000G028082P02AtanSeries.lo = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_555bcaa7f8eceead : q11EdgeS000G028082P02AtanSeries.hi = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanSeries_exact : atser q11EdgeS000G028082P02AtanRatio = q11EdgeS000G028082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P02AtanRatio q11EdgeS000G028082P02AtanDown q11EdgeS000G028082P02AtanUp q11EdgeS000G028082P02AtanH0 q11EdgeS000G028082P02AtanP6 q11EdgeS000G028082P02AtanSeries
    q11EdgeS000G028082P02AtanDown_exact q11EdgeS000G028082P02AtanUp_exact q11EdgeS000G028082P02AtanH0_exact q11EdgeS000G028082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02AtanDown = N3.frac (7219981203) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G028082P02AtanUp = N3.frac (28879924813) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P02AtanH0 = N3.frac (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_caa5b845f525b31a
  have hBridge7 : q11EdgeS000G028082P02AtanP6 = N3.frac (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fb1b3e2947387996
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7219981203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7219981203 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7219981203 : Int) * (947892827265389591164517857610923535130162026331875634271423750556766127583569912626696561494844371372367254665785157 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6843768395314638740679673812508698411110079988460533119173382079067612225620474580801101529977509942718842892299682880776403871 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanH0) = N3.frac (6843768395314638740679673812508698411110079988460533119173382079067612225620474580801101529977509942718842892299682880776403871) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7219981203 : Int) * (20064706102063648834409710927415271648222416862850885108381802066440605060320762849118343103768411402596196423781128241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) = N3.frac (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) / (13 : Rat)) = N3.frac (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6843768395314638740679673812508698411110079988460533119173382079067612225620474580801101529977509942718842892299682880776403871 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanH0) - ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) / (13 : Rat))) = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6843768395314638740679673812508698411110079988460533119173382079067612225620474580801101529977509942718842892299682880776403871 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (144866800900618944094030972496601958675304678113013619474429228666967725651462588921255162331712608791915403578995568086152453923 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6722306757203736662458945715272104447451606769637382541317770861046339555944082385900365464602364690989834301692676800184207473773219628725529591141283 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanH0) + ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) / (13 : Rat))) = N3.frac (6722306757203736662458945715272104447451606769637382541317770861046339555944082385900365464602364690989834301692676800184207473773219628725529591141283) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28879924813 : Int) * 274877906944 - (7219981203 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G028082P02AtanUp - q11EdgeS000G028082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6722306757203736662458945715272104447451606769637382541317770861046339555944082385900365464602364690989834301692676800184207473773219628725529591141283 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanH0) + ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P02AtanUp - q11EdgeS000G028082P02AtanDown)) = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P02AtanSeries.lo = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c0511f333040034
  have hBridge52 : q11EdgeS000G028082P02AtanSeries.hi = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_555bcaa7f8eceead
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanH0) - ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) / (13 : Rat))) = q11EdgeS000G028082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanH0) + ((q11EdgeS000G028082P02AtanDown * q11EdgeS000G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P02AtanUp - q11EdgeS000G028082P02AtanDown)) = q11EdgeS000G028082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e7d9dd610086bb1 : q11EdgeS000G028082P02AtanShifted.lo = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66caa748c0787e2c : q11EdgeS000G028082P02AtanShifted.hi = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanShifted_exact : atanS q11EdgeS000G028082P02AtanReduced = q11EdgeS000G028082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P02AtanReduced q11EdgeS000G028082P02AtanRatio q11EdgeS000G028082P02AtanIndex q11EdgeS000G028082P02AtanSeries q11EdgeS000G028082P02AtanShifted
    q11EdgeS000G028082P02AtanIndex_exact q11EdgeS000G028082P02AtanRatio_exact q11EdgeS000G028082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02AtanSeries.lo = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c0511f333040034
  have hBridge5 : q11EdgeS000G028082P02AtanSeries.hi = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_555bcaa7f8eceead
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P02AtanSeries.lo) = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P02AtanSeries.hi) = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P02AtanShifted.lo = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e7d9dd610086bb1
  have hBridge17 : q11EdgeS000G028082P02AtanShifted.hi = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66caa748c0787e2c
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P02AtanSeries.lo) = q11EdgeS000G028082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P02AtanSeries.hi) = q11EdgeS000G028082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5fd6ea66a89914e0 : q11EdgeS000G028082P02AtanPositive.lo = N3.frac (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a56aada8feb953f : q11EdgeS000G028082P02AtanPositive.hi = N3.frac (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P02AtanPositive_exact : atanP q11EdgeS000G028082P02AtanMagnitude = q11EdgeS000G028082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P02AtanMagnitude q11EdgeS000G028082P02AtanReduced q11EdgeS000G028082P02AtanShifted q11EdgeS000G028082P02AtanPositive
    q11EdgeS000G028082P02AtanReduced_exact q11EdgeS000G028082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02AtanMagnitude = N3.frac (9530446093376294468069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (9530446093376294468069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9280118075326294468068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P02AtanShifted.lo = N3.frac (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e7d9dd610086bb1
  have hBridge24 : q11EdgeS000G028082P02AtanShifted.hi = N3.frac (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66caa748c0787e2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6722306757436557642625314514452863849594292382081540941973132582115706496545624762668849087402210208354467047013100251105126655888889432319207437751203 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P02AtanShifted.hi) = N3.frac (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6722306757203736662347398278578627860499202920814999033137786258899319068948771879826800315850738497520467826697258091414432613017393041299192201620573 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P02AtanShifted.lo) = N3.frac (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P02AtanPositive.lo = N3.frac (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fd6ea66a89914e0
  have hBridge46 : q11EdgeS000G028082P02AtanPositive.hi = N3.frac (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a56aada8feb953f
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P02AtanShifted.hi) = q11EdgeS000G028082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P02AtanShifted.lo) = q11EdgeS000G028082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P02AtanValue_exact : atanI q11EdgeS000G028082P02AtanArgument = q11EdgeS000G028082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P02AtanArgument q11EdgeS000G028082P02AtanMagnitude q11EdgeS000G028082P02AtanPositive q11EdgeS000G028082P02AtanValue
    q11EdgeS000G028082P02AtanMagnitude_exact q11EdgeS000G028082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02AtanArgument = N3.frac (9530446093376294468069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (9530446093376294468069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530446093376294468069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P02AtanPositive.lo = N3.frac (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fd6ea66a89914e0
  have hBridge10 : q11EdgeS000G028082P02AtanPositive.hi = N3.frac (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6a56aada8feb953f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698235540134 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2978088195949243030042743484121017367975465429383081491721190074146544018996561322799520650857644649401085333970421920194814442325018111894095041325709442032894738432 rfl
  have hInt13 : (7541367778921177390468700234039927025368743993416107296821186903431267360840795326987531529620462008146928258766697022632285594966852686175213066592529631768162025257 : Int) * 1099511627776 < ((1698235540134 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1904521646029363569352535933102356807109451353128849948919460108017513966251228342419895613465098261741081475486653125927597157135868721842774437074290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P02AtanPositive.lo) = N3.frac (1698235540134) 1099511627776 := root129_rdn_cert (1698235540134 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698235540136 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2978088225130993805353800990272291778039161566063482548165444699781008213659425899354465447281685412027149355545374588122191910877416476364972253558469607343075098623 rfl
  have hInt17 : (7541367778925618098277344778837631261160655415932265326541279805581444270920220289683516629184752403594340327658421862365202354819639930436205664219400830768389341399 : Int) * 1099511627776 ≤ (1698235540136 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1904521616847612794041478426951082397045755216448448892475205482383049771588363765864950817041057499115017453911700458000219688583470357371897224841530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G028082P02AtanPositive.hi) = N3.frac (1698235540136) 1099511627776 := root129_rup_cert (1698235540136 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P02AtanValue.lo = N3.frac (849117770067) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G028082P02AtanValue.hi = N3.frac (212279442517) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698235540134 : Int) * 549755813888 = (849117770067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P02AtanPositive.lo) = q11EdgeS000G028082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698235540136 : Int) * 137438953472 = (212279442517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P02AtanPositive.hi) = q11EdgeS000G028082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P02 : EV := ⟨⟨((-658825719307 : Rat) / 1099511627776), ((-82353214913 : Rat) / 137438953472)⟩, ⟨((1418195366035 : Rat) / 2199023255552), ((1418195366037 : Rat) / 2199023255552)⟩, ⟨((849117770067 : Rat) / 549755813888), ((212279442517 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G028082P02AtU_exact : edge q11EdgeS000G028082P02U q11EdgeS000G028082Y = q11EdgeS000G028082P02 := by
  refine q11Edge082_exact q11EdgeS000G028082P02U q11EdgeS000G028082Y q11EdgeS000G028082P02LogArgument q11EdgeS000G028082P02AtanArgument q11EdgeS000G028082P02LogValue q11EdgeS000G028082P02AtanValue q11EdgeS000G028082P02
    q11EdgeS000G028082P02LogArgument_exact q11EdgeS000G028082P02AtanArgument_exact q11EdgeS000G028082P02LogValue_exact q11EdgeS000G028082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P02U = N3.frac (9530446093376294468069) (5002389890224093405000) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (5002389890224093405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002389890224093404999 rfl
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (9530446093376294468069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530446093376294468069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P02LogValue.lo = N3.frac (1418195366035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P02LogValue.hi = N3.frac (1418195366037) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418195366035 : Int) * (2199023255552 : Int) = (1418195366035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) = N3.frac (1418195366035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418195366037 : Int) * (2199023255552 : Int) = (1418195366037 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) = N3.frac (1418195366037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P02AtanValue.lo = N3.frac (849117770067) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G028082P02AtanValue.hi = N3.frac (212279442517) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418195366035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780827889517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780827889517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9530446093376294468069 : Int) * (-780827889517 : Int) * (11000371701940997778290832834560000 : Int) = (-7441638109246549522420239416332673 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7441638109246549522420239416332673) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (849117770067 : Int) * (4297020196070702257144856576 : Int) = (332121825737355821420859375 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.lo) = N3.frac (332121825737355821420859375) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000371701940997778290832834560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7441638109246549522420239416332673 : Int) * 4297020196070702257144856576 + (332121825737355821420859375 : Int) * 11000371701940997778290832834560000) * (11000371701940997778290832834560000 : Int) = (-6591406235358918619582839416332673 : Int) * 11000371701940997778290832834560000 * 4297020196070702257144856576 := rfl
  have hBridge57 : ((q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.lo)) = N3.frac (-6591406235358918619582839416332673) (11000371701940997778290832834560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418195366037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780827889515 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780827889515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2200074340388199555658166566912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9530446093376294468069 : Int) * (-780827889515 : Int) * (2200074340388199555658166566912000 : Int) = (-1488327621845497726046697365479307 : Int) * 5002389890224093405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1488327621845497726046697365479307) (2200074340388199555658166566912000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (212279442517 : Int) * (1074255049017675564286214144 : Int) = (83030456434436739737265625 : Int) * 1000477978044818681 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.hi) = N3.frac (83030456434436739737265625) (1074255049017675564286214144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2200074340388199555658166566912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074255049017675564286214144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2200074340388199555658166566912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1488327621845497726046697365479307 : Int) * 1074255049017675564286214144 + (83030456434436739737265625 : Int) * 2200074340388199555658166566912000) * (2200074340388199555658166566912000 : Int) = (-1318281247067771283064777365479307 : Int) * 2200074340388199555658166566912000 * 1074255049017675564286214144 := rfl
  have hBridge77 : ((q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.hi)) = N3.frac (-1318281247067771283064777365479307) (2200074340388199555658166566912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000371701940997778290832834560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-658825719307 : Int) * 11000371701940997778290832834560000 ≤ (-6591406235358918619582839416332673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3284890339104174545134678286794752 rfl
  have hInt80 : (-6591406235358918619582839416332673 : Int) * 1099511627776 < ((-658825719307 : Int)+1) * 11000371701940997778290832834560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7715481362836823233156154547765247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.lo))) = N3.frac (-658825719307) 1099511627776 := root129_rdn_cert (-658825719307 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2200074340388199555658166566912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-658825719304 : Int)-1) * 2200074340388199555658166566912000 < (-1318281247067771283064777365479307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668554759351547974107102621728767 rfl
  have hInt84 : (-1318281247067771283064777365479307 : Int) * 1099511627776 ≤ (-658825719304 : Int) * 2200074340388199555658166566912000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1531519581036651581551063945183232 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.hi))) = N3.frac (-658825719304) 1099511627776 := root129_rup_cert (-658825719304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P02.g.lo = N3.frac (-658825719307) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-658825719307 : Int) * 1099511627776 = (-658825719307 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.lo))) = q11EdgeS000G028082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P02.g.hi = N3.frac (-82353214913) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-658825719304 : Int) * 137438953472 = (-82353214913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P02AtanValue.hi))) = q11EdgeS000G028082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P02.l.lo = N3.frac (1418195366035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418195366035 : Int) * 2199023255552 = (1418195366035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.lo) = q11EdgeS000G028082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P02.l.hi = N3.frac (1418195366037) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418195366037 : Int) * 2199023255552 = (1418195366037 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P02LogValue.hi) = q11EdgeS000G028082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P02.a.lo = N3.frac (849117770067) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849117770067 : Int) * 549755813888 = (849117770067 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G028082P02AtanValue.lo = q11EdgeS000G028082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P02.a.hi = N3.frac (212279442517) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212279442517 : Int) * 137438953472 = (212279442517 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G028082P02AtanValue.hi = q11EdgeS000G028082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P02_exact : edge (q11EdgeS000G028082X - pinnedEdge 2) q11EdgeS000G028082Y = q11EdgeS000G028082P02 := by
  rw [q11EdgeS000G028082P02U_exact]
  exact q11EdgeS000G028082P02AtU_exact

end Li2Lean.P0.Q11Data
end
