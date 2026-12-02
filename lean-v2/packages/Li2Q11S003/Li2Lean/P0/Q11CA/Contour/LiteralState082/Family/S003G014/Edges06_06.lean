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
def q11EdgeS003G014082P06U : Rat := ((278040505634442668289 : Rat) / 202816461802779805000)
def q11EdgeS003G014082P06LogArgument : Rat := ((80260484241448060251859591235666086187521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082P06AtanArgument : Rat := ((278040505634442668289 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082P06U_exact : q11EdgeS003G014082X - pinnedEdge 6 = q11EdgeS003G014082P06U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (32 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (278040505634442668289 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 6) = N3.frac (278040505634442668289) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P06U = N3.frac (278040505634442668289) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (278040505634442668289 : Int) * 202816461802779805000 = (278040505634442668289 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 6) = q11EdgeS003G014082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P06LogArgument_exact : q11EdgeS003G014082P06U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P06LogArgument := by
  have hBridge1 : q11EdgeS003G014082P06U = N3.frac (278040505634442668289) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278040505634442668289 : Int) * (278040505634442668289 : Int) * (41134517178198439669195625315838025000000 : Int) = (77306522773456545171759591235666086187521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082P06U * q11EdgeS003G014082P06U) = N3.frac (77306522773456545171759591235666086187521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06U ^ 2) = (q11EdgeS003G014082P06U * q11EdgeS003G014082P06U) := pow_two q11EdgeS003G014082P06U
  have hBridge8 : (q11EdgeS003G014082P06U ^ 2) = N3.frac (77306522773456545171759591235666086187521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((77306522773456545171759591235666086187521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (80260484241448060251859591235666086187521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P06U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (80260484241448060251859591235666086187521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P06LogArgument = N3.frac (80260484241448060251859591235666086187521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80260484241448060251859591235666086187521 : Int) * 41134517178198439669195625315838025000000 = (80260484241448060251859591235666086187521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P06U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P06AtanArgument_exact : q11EdgeS003G014082P06U / q11EdgeS003G014082Y = q11EdgeS003G014082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P06U = N3.frac (278040505634442668289) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278040505634442668289 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (278040505634442668289 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P06U / q11EdgeS003G014082Y) = N3.frac (278040505634442668289) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P06AtanArgument = N3.frac (278040505634442668289) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (278040505634442668289 : Int) * 54350358490000000000 = (278040505634442668289 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P06U / q11EdgeS003G014082Y) = q11EdgeS003G014082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P06LogK : Int := 1
def q11EdgeS003G014082P06LogDown : Rat := ((1072667697691 : Rat) / 1099511627776)
def q11EdgeS003G014082P06LogUp : Rat := ((268166924423 : Rat) / 274877906944)
def q11EdgeS003G014082P06LogY : Rat := ((-26843930085 : Rat) / 2172179325467)
theorem q11EdgeS003G014082P06LogK_exact : logRed q11EdgeS003G014082P06LogArgument = q11EdgeS003G014082P06LogK := by
  have hBridge1 : q11EdgeS003G014082P06LogArgument = N3.frac (80260484241448060251859591235666086187521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7691659748682417621593599391317751485119 : Int) * 80260484241448060251859591235666086187521 + (15007744794362088212366500548728338950739 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P06LogArgument.num = (80260484241448060251859591235666086187521 : Int) ∧ q11EdgeS003G014082P06LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (-7691659748682417621593599391317751485119) (15007744794362088212366500548728338950739) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 80260484241448060251859591235666086187521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (80260484241448060251859591235666086187521 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 80260484241448060251859591235666086187521 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82269034356396879338391250631676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80260484241448060251859591235666086187521 : Int) * 1 * (82269034356396879338391250631676050000000 : Int) = (80260484241448060251859591235666086187521 : Int) * 41134517178198439669195625315838025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P06LogArgument / pow2z (1 : Int)) = N3.frac (80260484241448060251859591235666086187521) (82269034356396879338391250631676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (82269034356396879338391250631676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82269034356396879338391250631676049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (80260484241448060251859591235666086187521 : Int) * 3 ≤ (4 : Int) * 82269034356396879338391250631676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88294684701243336597986228819705941437437 rfl
  have hBridge42 : (q11EdgeS003G014082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (82269034356396879338391250631676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82269034356396879338391250631676049999999 rfl
  have hInt45 : (2 : Int) * 82269034356396879338391250631676050000000 ≤ (80260484241448060251859591235666086187521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76243384011550422078796272443646158562563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 80260484241448060251859591235666086187521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G014082P06LogDown_exact : rdn (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK) = q11EdgeS003G014082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogArgument = N3.frac (80260484241448060251859591235666086187521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82269034356396879338391250631676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80260484241448060251859591235666086187521 : Int) * 1 * (82269034356396879338391250631676050000000 : Int) = (80260484241448060251859591235666086187521 : Int) * 41134517178198439669195625315838025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK) = N3.frac (80260484241448060251859591235666086187521) (82269034356396879338391250631676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82269034356396879338391250631676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1072667697691 : Int) * 82269034356396879338391250631676050000000 ≤ (80260484241448060251859591235666086187521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66532816710593567667103661595324138183296 rfl
  have hInt18 : (80260484241448060251859591235666086187521 : Int) * 1099511627776 < ((1072667697691 : Int)+1) * 82269034356396879338391250631676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15736217645803311671287589036351911816703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK)) = N3.frac (1072667697691) 1099511627776 := root129_rdn_cert (1072667697691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P06LogDown = N3.frac (1072667697691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1072667697691 : Int) * 1099511627776 = (1072667697691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK)) = q11EdgeS003G014082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P06LogUp_exact : rup (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK) = q11EdgeS003G014082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogArgument = N3.frac (80260484241448060251859591235666086187521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82269034356396879338391250631676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80260484241448060251859591235666086187521 : Int) * 1 * (82269034356396879338391250631676050000000 : Int) = (80260484241448060251859591235666086187521 : Int) * 41134517178198439669195625315838025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK) = N3.frac (80260484241448060251859591235666086187521) (82269034356396879338391250631676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82269034356396879338391250631676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1072667697692 : Int)-1) * 82269034356396879338391250631676050000000 < (80260484241448060251859591235666086187521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66532816710593567667103661595324138183295 rfl
  have hInt18 : (80260484241448060251859591235666086187521 : Int) * 1099511627776 ≤ (1072667697692 : Int) * 82269034356396879338391250631676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15736217645803311671287589036351911816704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK)) = N3.frac (1072667697692) 1099511627776 := root129_rup_cert (1072667697692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P06LogUp = N3.frac (268166924423) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1072667697692 : Int) * 274877906944 = (268166924423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P06LogArgument / pow2z q11EdgeS003G014082P06LogK)) = q11EdgeS003G014082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P06LogY_exact : logCoordinate q11EdgeS003G014082P06LogDown = q11EdgeS003G014082P06LogY := by
  have hBridge1 : q11EdgeS003G014082P06LogDown = N3.frac (1072667697691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1072667697691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-26843930085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P06LogDown - (1 : Rat)) = N3.frac (-26843930085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1072667697691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2172179325467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P06LogDown + (1 : Rat)) = N3.frac (2172179325467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26843930085 : Int) * 1099511627776 * (2172179325467 : Int) = (-26843930085 : Int) * 1099511627776 * (2172179325467 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P06LogDown - (1 : Rat)) / (q11EdgeS003G014082P06LogDown + (1 : Rat))) = N3.frac (-26843930085) (2172179325467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P06LogDown = ((q11EdgeS003G014082P06LogDown - (1 : Rat)) / (q11EdgeS003G014082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P06LogDown = N3.frac (-26843930085) (2172179325467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt23 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26843930085 : Int) * 2172179325467 = (-26843930085 : Int) * 2172179325467 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P06LogDown = q11EdgeS003G014082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P06LogH0 : Rat := ((25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764 : Rat) / 25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939)
def q11EdgeS003G014082P06LogH1 : Rat := ((5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291 : Rat) / 16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953)
def q11EdgeS003G014082P06LogH2 : Rat := ((1155617524075845011920897157794967384354679573010536141245357237743994170784 : Rat) / 5777457300294899391841309580047130868360907597627597365784756117078237893295)
def q11EdgeS003G014082P06LogH3 : Rat := ((244921538513721160819848642610219230964315298725831 : Rat) / 1714247119758051090148638776589871277764323458817917)
def q11EdgeS003G014082P06LogH4 : Rat := ((51908478611090657575414004 : Rat) / 467117939176640840362040811)
def q11EdgeS003G014082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P06LogP1 : Rat := ((720596582408368107225 : Rat) / 4718363021986271114768089)
def q11EdgeS003G014082P06LogP2 : Rat := ((519259434578620048695053520898529097200625 : Rat) / 22262949607247416755177126968699626983952252711921)
def q11EdgeS003G014082P06LogP3 : Rat := ((374176573940655209823923912204581973819720451974157277337015625 : Rat) / 105044678187179988942569265091766015788380138138683588468813747583240688969)
def q11EdgeS003G014082P06LogP4 : Rat := ((269630360398908194307693020474820888622706259509186630730787643416170209211500390625 : Rat) / 495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241)
def q11EdgeS003G014082P06LogP5 : Rat := ((194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625 : Rat) / 2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449)
def q11EdgeS003G014082P06LogP6 : Rat := ((140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625 : Rat) / 11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961)
theorem q11EdgeS003G014082P06LogH6_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 6 0 = q11EdgeS003G014082P06LogH6 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P06LogH5_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 5 1 = q11EdgeS003G014082P06LogH5 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (720596582408368107225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4718363021986271114768089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH6)) = q11EdgeS003G014082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 5 0 q11EdgeS003G014082P06LogH6 q11EdgeS003G014082P06LogH5 q11EdgeS003G014082P06LogH6_exact hBridge32
theorem q11EdgeS003G014082P06LogH4_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 4 2 = q11EdgeS003G014082P06LogH4 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH4 = N3.frac (51908478611090657575414004) (467117939176640840362040811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51901993241848982262448979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (720596582408368107225 : Int) * (1 : Int) * (51901993241848982262448979 : Int) = (720596582408368107225 : Int) * 4718363021986271114768089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH5) = N3.frac (720596582408368107225) (51901993241848982262448979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51901993241848982262448979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467117939176640840362040811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51901993241848982262448979 + (720596582408368107225 : Int) * 9) * (467117939176640840362040811 : Int) = (51908478611090657575414004 : Int) * 9 * 51901993241848982262448979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH5)) = N3.frac (51908478611090657575414004) (467117939176640840362040811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467117939176640840362040811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467117939176640840362040811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51908478611090657575414004 : Int) * 467117939176640840362040811 = (51908478611090657575414004 : Int) * 467117939176640840362040811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH5)) = q11EdgeS003G014082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 4 1 q11EdgeS003G014082P06LogH5 q11EdgeS003G014082P06LogH4 q11EdgeS003G014082P06LogH5_exact hBridge32
theorem q11EdgeS003G014082P06LogH3_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 3 3 = q11EdgeS003G014082P06LogH3 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH3 = N3.frac (244921538513721160819848642610219230964315298725831) (1714247119758051090148638776589871277764323458817917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P06LogH4 = N3.frac (51908478611090657575414004) (467117939176640840362040811) := rfl
  have hInt19 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467117939176640840362040811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244892445679721584306948396655695896823474779831131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (720596582408368107225 : Int) * (51908478611090657575414004 : Int) * (244892445679721584306948396655695896823474779831131 : Int) = (4156119142796644700035136360476305834359842100 : Int) * 4718363021986271114768089 * 467117939176640840362040811 := rfl
  have hBridge23 : ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH4) = N3.frac (4156119142796644700035136360476305834359842100) (244892445679721584306948396655695896823474779831131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244892445679721584306948396655695896823474779831131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1714247119758051090148638776589871277764323458817917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 244892445679721584306948396655695896823474779831131 + (4156119142796644700035136360476305834359842100 : Int) * 7) * (1714247119758051090148638776589871277764323458817917 : Int) = (244921538513721160819848642610219230964315298725831 : Int) * 7 * 244892445679721584306948396655695896823474779831131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH4)) = N3.frac (244921538513721160819848642610219230964315298725831) (1714247119758051090148638776589871277764323458817917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1714247119758051090148638776589871277764323458817917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1714247119758051090148638776589871277764323458817917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244921538513721160819848642610219230964315298725831 : Int) * 1714247119758051090148638776589871277764323458817917 = (244921538513721160819848642610219230964315298725831 : Int) * 1714247119758051090148638776589871277764323458817917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH4)) = q11EdgeS003G014082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 3 2 q11EdgeS003G014082P06LogH4 q11EdgeS003G014082P06LogH3 q11EdgeS003G014082P06LogH4_exact hBridge32
theorem q11EdgeS003G014082P06LogH2_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 2 4 = q11EdgeS003G014082P06LogH2 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH2 = N3.frac (1155617524075845011920897157794967384354679573010536141245357237743994170784) (5777457300294899391841309580047130868360907597627597365784756117078237893295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P06LogH3 = N3.frac (244921538513721160819848642610219230964315298725831) (1714247119758051090148638776589871277764323458817917) := rfl
  have hInt19 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1714247119758051090148638776589871277764323458817917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1155491460058979878368261916009426173672181519525519473156951223415647578659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (720596582408368107225 : Int) * (244921538513721160819848642610219230964315298725831 : Int) * (1155491460058979878368261916009426173672181519525519473156951223415647578659 : Int) = (25212803373026710527048357108242136499610697003333617681202865669318425 : Int) * 4718363021986271114768089 * 1714247119758051090148638776589871277764323458817917 := rfl
  have hBridge23 : ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH3) = N3.frac (25212803373026710527048357108242136499610697003333617681202865669318425) (1155491460058979878368261916009426173672181519525519473156951223415647578659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1155491460058979878368261916009426173672181519525519473156951223415647578659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5777457300294899391841309580047130868360907597627597365784756117078237893295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1155491460058979878368261916009426173672181519525519473156951223415647578659 + (25212803373026710527048357108242136499610697003333617681202865669318425 : Int) * 5) * (5777457300294899391841309580047130868360907597627597365784756117078237893295 : Int) = (1155617524075845011920897157794967384354679573010536141245357237743994170784 : Int) * 5 * 1155491460058979878368261916009426173672181519525519473156951223415647578659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH3)) = N3.frac (1155617524075845011920897157794967384354679573010536141245357237743994170784) (5777457300294899391841309580047130868360907597627597365784756117078237893295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5777457300294899391841309580047130868360907597627597365784756117078237893295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5777457300294899391841309580047130868360907597627597365784756117078237893295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1155617524075845011920897157794967384354679573010536141245357237743994170784 : Int) * 5777457300294899391841309580047130868360907597627597365784756117078237893295 = (1155617524075845011920897157794967384354679573010536141245357237743994170784 : Int) * 5777457300294899391841309580047130868360907597627597365784756117078237893295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH3)) = q11EdgeS003G014082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 2 3 q11EdgeS003G014082P06LogH3 q11EdgeS003G014082P06LogH2 q11EdgeS003G014082P06LogH3_exact hBridge32
theorem q11EdgeS003G014082P06LogH1_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 1 5 = q11EdgeS003G014082P06LogH1 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH1 = N3.frac (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291) (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P06LogH2 = N3.frac (1155617524075845011920897157794967384354679573010536141245357237743994170784) (5777457300294899391841309580047130868360907597627597365784756117078237893295) := rfl
  have hInt19 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5777457300294899391841309580047130868360907597627597365784756117078237893295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5452028177363216987493261714948576323226736171742984626341499855035136954492277499516515889170612651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (720596582408368107225 : Int) * (1155617524075845011920897157794967384354679573010536141245357237743994170784 : Int) * (5452028177363216987493261714948576323226736171742984626341499855035136954492277499516515889170612651 : Int) = (166546807684054793066968288228232497544015072279228273734111497574021075998268777784499094862880 : Int) * 4718363021986271114768089 * 5777457300294899391841309580047130868360907597627597365784756117078237893295 := rfl
  have hBridge23 : ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH2) = N3.frac (166546807684054793066968288228232497544015072279228273734111497574021075998268777784499094862880) (5452028177363216987493261714948576323226736171742984626341499855035136954492277499516515889170612651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5452028177363216987493261714948576323226736171742984626341499855035136954492277499516515889170612651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5452028177363216987493261714948576323226736171742984626341499855035136954492277499516515889170612651 + (166546807684054793066968288228232497544015072279228273734111497574021075998268777784499094862880 : Int) * 3) * (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 : Int) = (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291 : Int) * 3 * 5452028177363216987493261714948576323226736171742984626341499855035136954492277499516515889170612651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH2)) = N3.frac (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291) (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291 : Int) * 16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 = (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291 : Int) * 16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH2)) = q11EdgeS003G014082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 1 4 q11EdgeS003G014082P06LogH2 q11EdgeS003G014082P06LogH1 q11EdgeS003G014082P06LogH2_exact hBridge32
theorem q11EdgeS003G014082P06LogH0_exact : hsum (q11EdgeS003G014082P06LogY ^ 2) 0 6 = q11EdgeS003G014082P06LogH0 := by
  have hBridge1 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt2 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge6 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge8 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P06LogH0 = N3.frac (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764) (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P06LogH1 = N3.frac (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291) (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953) := rfl
  have hInt19 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (720596582408368107225 : Int) * (5452527817786269151872462619813261020719368216959822311162702189527859017720272305849869386455201291 : Int) * (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) = (1309690970327780940637457962301588331485638034775574098469629808246509694700320219725916607025850867592256655154015475825 : Int) * 4718363021986271114768089 * 16356084532089650962479785144845728969680208515228953879024499565105410863476832498549547667511837953 := rfl
  have hBridge23 : ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH1) = N3.frac (1309690970327780940637457962301588331485638034775574098469629808246509694700320219725916607025850867592256655154015475825) (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 + (1309690970327780940637457962301588331485638034775574098469629808246509694700320219725916607025850867592256655154015475825 : Int) * 1) * (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) = (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764 : Int) * 1 * 25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH1)) = N3.frac (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764) (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764 : Int) * 25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 = (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764 : Int) * 25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P06LogY ^ 2) * q11EdgeS003G014082P06LogH1)) = q11EdgeS003G014082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 0 5 q11EdgeS003G014082P06LogH1 q11EdgeS003G014082P06LogH0 q11EdgeS003G014082P06LogH1_exact hBridge32
theorem q11EdgeS003G014082P06LogP0_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P06LogP0 := by
  have hBridge1 : q11EdgeS003G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P06LogP1_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P06LogP1 := by
  have hBridge1 : q11EdgeS003G014082P06LogP1 = N3.frac (720596582408368107225) (4718363021986271114768089) := rfl
  have hBridge2 : q11EdgeS003G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt4 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge8 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge10 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (720596582408368107225 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 1 * 4718363021986271114768089 := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogP0 * (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (720596582408368107225 : Int) * 4718363021986271114768089 = (720596582408368107225 : Int) * 4718363021986271114768089 := rfl
  have hBridge19 : (q11EdgeS003G014082P06LogP0 * (q11EdgeS003G014082P06LogY ^ 2)) = q11EdgeS003G014082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 0 q11EdgeS003G014082P06LogP0 q11EdgeS003G014082P06LogP1 q11EdgeS003G014082P06LogP0_exact hBridge19
theorem q11EdgeS003G014082P06LogP2_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P06LogP2 := by
  have hBridge1 : q11EdgeS003G014082P06LogP2 = N3.frac (519259434578620048695053520898529097200625) (22262949607247416755177126968699626983952252711921) := rfl
  have hBridge2 : q11EdgeS003G014082P06LogP1 = N3.frac (720596582408368107225) (4718363021986271114768089) := rfl
  have hBridge3 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt4 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge8 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge10 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge9.trans hBridge8
  have hInt11 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22262949607247416755177126968699626983952252711921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (720596582408368107225 : Int) * (720596582408368107225 : Int) * (22262949607247416755177126968699626983952252711921 : Int) = (519259434578620048695053520898529097200625 : Int) * 4718363021986271114768089 * 4718363021986271114768089 := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogP1 * (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (519259434578620048695053520898529097200625) (22262949607247416755177126968699626983952252711921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22262949607247416755177126968699626983952252711921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22262949607247416755177126968699626983952252711921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (519259434578620048695053520898529097200625 : Int) * 22262949607247416755177126968699626983952252711921 = (519259434578620048695053520898529097200625 : Int) * 22262949607247416755177126968699626983952252711921 := rfl
  have hBridge19 : (q11EdgeS003G014082P06LogP1 * (q11EdgeS003G014082P06LogY ^ 2)) = q11EdgeS003G014082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 1 q11EdgeS003G014082P06LogP1 q11EdgeS003G014082P06LogP2 q11EdgeS003G014082P06LogP1_exact hBridge19
theorem q11EdgeS003G014082P06LogP3_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P06LogP3 := by
  have hBridge1 : q11EdgeS003G014082P06LogP3 = N3.frac (374176573940655209823923912204581973819720451974157277337015625) (105044678187179988942569265091766015788380138138683588468813747583240688969) := rfl
  have hBridge2 : q11EdgeS003G014082P06LogP2 = N3.frac (519259434578620048695053520898529097200625) (22262949607247416755177126968699626983952252711921) := rfl
  have hBridge3 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt4 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge8 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge10 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge9.trans hBridge8
  have hInt11 : (22262949607247416755177126968699626983952252711921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105044678187179988942569265091766015788380138138683588468813747583240688969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519259434578620048695053520898529097200625 : Int) * (720596582408368107225 : Int) * (105044678187179988942569265091766015788380138138683588468813747583240688969 : Int) = (374176573940655209823923912204581973819720451974157277337015625 : Int) * 22262949607247416755177126968699626983952252711921 * 4718363021986271114768089 := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogP2 * (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (374176573940655209823923912204581973819720451974157277337015625) (105044678187179988942569265091766015788380138138683588468813747583240688969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105044678187179988942569265091766015788380138138683588468813747583240688969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105044678187179988942569265091766015788380138138683588468813747583240688969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (374176573940655209823923912204581973819720451974157277337015625 : Int) * 105044678187179988942569265091766015788380138138683588468813747583240688969 = (374176573940655209823923912204581973819720451974157277337015625 : Int) * 105044678187179988942569265091766015788380138138683588468813747583240688969 := rfl
  have hBridge19 : (q11EdgeS003G014082P06LogP2 * (q11EdgeS003G014082P06LogY ^ 2)) = q11EdgeS003G014082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 2 q11EdgeS003G014082P06LogP2 q11EdgeS003G014082P06LogP3 q11EdgeS003G014082P06LogP2_exact hBridge19
theorem q11EdgeS003G014082P06LogP4_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P06LogP4 := by
  have hBridge1 : q11EdgeS003G014082P06LogP4 = N3.frac (269630360398908194307693020474820888622706259509186630730787643416170209211500390625) (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241) := rfl
  have hBridge2 : q11EdgeS003G014082P06LogP3 = N3.frac (374176573940655209823923912204581973819720451974157277337015625) (105044678187179988942569265091766015788380138138683588468813747583240688969) := rfl
  have hBridge3 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt4 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge8 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge10 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge9.trans hBridge8
  have hInt11 : (105044678187179988942569265091766015788380138138683588468813747583240688969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (374176573940655209823923912204581973819720451974157277337015625 : Int) * (720596582408368107225 : Int) * (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 : Int) = (269630360398908194307693020474820888622706259509186630730787643416170209211500390625 : Int) * 105044678187179988942569265091766015788380138138683588468813747583240688969 * 4718363021986271114768089 := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogP3 * (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (269630360398908194307693020474820888622706259509186630730787643416170209211500390625) (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (269630360398908194307693020474820888622706259509186630730787643416170209211500390625 : Int) * 495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 = (269630360398908194307693020474820888622706259509186630730787643416170209211500390625 : Int) * 495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 := rfl
  have hBridge19 : (q11EdgeS003G014082P06LogP3 * (q11EdgeS003G014082P06LogY ^ 2)) = q11EdgeS003G014082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 3 q11EdgeS003G014082P06LogP3 q11EdgeS003G014082P06LogP4 q11EdgeS003G014082P06LogP3_exact hBridge19
theorem q11EdgeS003G014082P06LogP5_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P06LogP5 := by
  have hBridge1 : q11EdgeS003G014082P06LogP5 = N3.frac (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625) (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449) := rfl
  have hBridge2 : q11EdgeS003G014082P06LogP4 = N3.frac (269630360398908194307693020474820888622706259509186630730787643416170209211500390625) (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241) := rfl
  have hBridge3 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt4 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge8 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge10 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge9.trans hBridge8
  have hInt11 : (495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269630360398908194307693020474820888622706259509186630730787643416170209211500390625 : Int) * (720596582408368107225 : Int) * (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 : Int) = (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625 : Int) * 495638925214837907953932883177143302111521470158453147849227259548648814044752499956046899015510241 * 4718363021986271114768089 := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogP4 * (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625) (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625 : Int) * 2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 = (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625 : Int) * 2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 := rfl
  have hBridge19 : (q11EdgeS003G014082P06LogP4 * (q11EdgeS003G014082P06LogY ^ 2)) = q11EdgeS003G014082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 4 q11EdgeS003G014082P06LogP4 q11EdgeS003G014082P06LogP5 q11EdgeS003G014082P06LogP4_exact hBridge19
theorem q11EdgeS003G014082P06LogP6_exact : (q11EdgeS003G014082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P06LogP6 := by
  have hBridge1 : q11EdgeS003G014082P06LogP6 = N3.frac (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625) (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961) := rfl
  have hBridge2 : q11EdgeS003G014082P06LogP5 = N3.frac (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625) (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449) := rfl
  have hBridge3 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hInt4 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge8 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge10 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge9.trans hBridge8
  have hInt11 : (2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194294716216989841276412182125387067431370595250071976057627939904333824763311757870172517971879384765625 : Int) * (720596582408368107225 : Int) * (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 : Int) = (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625 : Int) * 2338604376990710020692934366735440428355615461061017997756471342018113907896843754472074826573260055648210956287402719499449 * 4718363021986271114768089 := rfl
  have hBridge15 : (q11EdgeS003G014082P06LogP5 * (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625) (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625 : Int) * 11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 = (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625 : Int) * 11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 := rfl
  have hBridge19 : (q11EdgeS003G014082P06LogP5 * (q11EdgeS003G014082P06LogY ^ 2)) = q11EdgeS003G014082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06LogY ^ 2) 5 q11EdgeS003G014082P06LogP5 q11EdgeS003G014082P06LogP6 q11EdgeS003G014082P06LogP5_exact hBridge19
def q11EdgeS003G014082P06LogPositive : QI := ⟨((367473166071 : Rat) / 549755813888), ((45934145759 : Rat) / 68719476736)⟩
theorem q11EdgeS003G014082P06LogPositive_exact : logPos q11EdgeS003G014082P06LogArgument q11EdgeS003G014082P06LogK = q11EdgeS003G014082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P06LogArgument q11EdgeS003G014082P06LogK q11EdgeS003G014082P06LogDown q11EdgeS003G014082P06LogUp q11EdgeS003G014082P06LogY q11EdgeS003G014082P06LogH0 q11EdgeS003G014082P06LogP6 q11EdgeS003G014082P06LogPositive
    q11EdgeS003G014082P06LogDown_exact q11EdgeS003G014082P06LogUp_exact q11EdgeS003G014082P06LogY_exact q11EdgeS003G014082P06LogH0_exact q11EdgeS003G014082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P06LogDown = N3.frac (1072667697691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P06LogUp = N3.frac (268166924423) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G014082P06LogY = N3.frac (-26843930085) (2172179325467) := rfl
  have hBridge7 : q11EdgeS003G014082P06LogH0 = N3.frac (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764) (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939) := rfl
  have hBridge8 : q11EdgeS003G014082P06LogP6 = N3.frac (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625) (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1072667697691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072667697690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2172179325467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172179325466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26843930085 : Int) * 1 < (0 : Int) * 2172179325467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26843930084 rfl
  have hBridge16 : q11EdgeS003G014082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082P06LogY) = N3.frac (26843930085) (2172179325467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26843930085) (2172179325467))
  have hInt18 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26843930085 : Int) * (25725957837868138008562915492052146300243255709705973549419654392007499496559981619412549008912886462997912775816583929969764 : Int) * (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) = (-690585813569390062150994034792411188457921374764124209867480494823912499281328844600395544366893566068258910054948657799642880979949940 : Int) * 2172179325467 * 25724648146897810227622278034089844711911770071671197975321184762199252986865281299192823092305860612130320519161429914493939 := rfl
  have hBridge22 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0) = N3.frac (-690585813569390062150994034792411188457921374764124209867480494823912499281328844600395544366893566068258910054948657799642880979949940) (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-690585813569390062150994034792411188457921374764124209867480494823912499281328844600395544366893566068258910054948657799642880979949940 : Int) * (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) = (-1381171627138780124301988069584822376915842749528248419734960989647824998562657689200791088733787132136517820109897315599285761959899880 : Int) * 1 * 55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) = N3.frac (-1381171627138780124301988069584822376915842749528248419734960989647824998562657689200791088733787132136517820109897315599285761959899880) (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23968661696491864175243953443162669789698123041415968486440772613977441857001704363662932970381597565402536441595279591465907897855465350190310490469167779467787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26843930085 : Int) * (140008108485966615457855789531817037071525464859949553770905996930433400453438263314796372384899705226760926226485781494140625 : Int) * (23968661696491864175243953443162669789698123041415968486440772613977441857001704363662932970381597565402536441595279591465907897855465350190310490469167779467787 : Int) = (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * 2172179325467 * 11034384415448207368067846149062755506194598468532560497341105510116732919266317982455505819057952937611388240117220194668396481006614955033798282961 := rfl
  have hBridge32 : ((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) = N3.frac (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125) (23968661696491864175243953443162669789698123041415968486440772613977441857001704363662932970381597565402536441595279591465907897855465350190310490469167779467787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2172179325467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26843930085 : Int) * (-26843930085 : Int) * (4718363021986271114768089 : Int) = (720596582408368107225 : Int) * 2172179325467 * 2172179325467 := rfl
  have hBridge37 : (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) = N3.frac (720596582408368107225) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082P06LogY ^ 2) = (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogY) := pow_two q11EdgeS003G014082P06LogY
  have hBridge39 : (q11EdgeS003G014082P06LogY ^ 2) = N3.frac (720596582408368107225) (4718363021986271114768089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4718363021986271114768089 - (720596582408368107225 : Int) * 1) * (4718363021986271114768089 : Int) = (4717642425403862746660864 : Int) * 1 * 4718363021986271114768089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2)) = N3.frac (4717642425403862746660864) (4718363021986271114768089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23968661696491864175243953443162669789698123041415968486440772613977441857001704363662932970381597565402536441595279591465907897855465350190310490469167779467787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4718363021986271114768089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23965001160915666907648883959474836511717575726640205653605171205590936926821279330567350165304098985931121732972791304798720010742561939012812026925335405658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4717642425403862746660864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * 4718363021986271114768089 * (23965001160915666907648883959474836511717575726640205653605171205590936926821279330567350165304098985931121732972791304798720010742561939012812026925335405658112 : Int) = (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * 23968661696491864175243953443162669789698123041415968486440772613977441857001704363662932970381597565402536441595279591465907897855465350190310490469167779467787 * (4717642425403862746660864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))) = N3.frac (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125) (23965001160915666907648883959474836511717575726640205653605171205590936926821279330567350165304098985931121732972791304798720010742561939012812026925335405658112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23965001160915666907648883959474836511717575726640205653605171205590936926821279330567350165304098985931121732972791304798720010742561939012812026925335405658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * (11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 : Int) = (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * 1 * 23965001160915666907648883959474836511717575726640205653605171205590936926821279330567350165304098985931121732972791304798720010742561939012812026925335405658112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2)))) = N3.frac (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125) (11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G014082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G014082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((268166924423 : Int) * 1099511627776 - (1072667697691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G014082P06LogUp - q11EdgeS003G014082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1072667697691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1072667697691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1072667697691 : Int) = (1 : Int) * 1099511627776 * (1072667697691 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082P06LogUp - q11EdgeS003G014082P06LogDown) / q11EdgeS003G014082P06LogDown) = N3.frac (1) (1072667697691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1381171627138780124301988069584822376915842749528248419734960989647824998562657689200791088733787132136517820109897315599285761959899880 : Int) * 11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 - (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * 55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513) * (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) = (-3257936932476997122050118791649368436481316391614208650239507426045514635379784270453424581087521705479754096429856516328660124395890062739351874882390117382535 : Int) * 55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 * 11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) = N3.frac (-3257936932476997122050118791649368436481316391614208650239507426045514635379784270453424581087521705479754096429856516328660124395890062739351874882390117382535) (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3257936932476997122050118791649368436481316391614208650239507426045514635379784270453424581087521705479754096429856516328660124395890062739351874882390117382535 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616) * (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 : Int) = (42011291739915758068995931310663374244257857111661634947581229962862056248757711884221377093235555612594738816115069424701389571978166650551012227891060065142010379748550438861 : Int) * 131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogK : Rat) * L2.lo)) = N3.frac (42011291739915758068995931310663374244257857111661634947581229962862056248757711884221377093235555612594738816115069424701389571978166650551012227891060065142010379748550438861) (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1381171627138780124301988069584822376915842749528248419734960989647824998562657689200791088733787132136517820109897315599285761959899880 : Int) * 11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 + (3758367875530383028994761078204571426159882722997610138053148688707778810520904038286214166311872396844279374633627193675297774658203125 : Int) * 55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513) * (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) = (-3257936932476997122050036107556106768054678506870488149668131908625608687956747101182273009953690245590911799718197655135929550249648122941091018331347636913785 : Int) * 55878548859604396948815933631351209717595285654300741063444987229429252152460311743281875876212405382108163343210584080148639903679844513 * 11982500580457833453824441979737418255858787863320102826802585602795468463410639665283675082652049492965560866486395652399360005371280969506406013462667702829056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) = N3.frac (-3257936932476997122050036107556106768054678506870488149668131908625608687956747101182273009953690245590911799718197655135929550249648122941091018331347636913785) (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1072667697691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3257936932476997122050036107556106768054678506870488149668131908625608687956747101182273009953690245590911799718197655135929550249648122941091018331347636913785 : Int) * 1072667697691 + (1 : Int) * 131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616) * (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) = (-3257936932354118893621267349594907858169054204264608266071844090582185721559032522371109031777505718436805623479785395247947223329816237524036030945645212927609 : Int) * 131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 * 1072667697691 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogUp - q11EdgeS003G014082P06LogDown) / q11EdgeS003G014082P06LogDown)) = N3.frac (-3257936932354118893621267349594907858169054204264608266071844090582185721559032522371109031777505718436805623479785395247947223329816237524036030945645212927609) (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3257936932354118893621267349594907858169054204264608266071844090582185721559032522371109031777505718436805623479785395247947223329816237524036030945645212927609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616) * (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 : Int) = (42011291739974350974307829994420916256617634108811441916738501348989456668429524032178733404274303888046908663059517736270285899281778490509064292784701057840439709691296288819 : Int) * 131807506385036167992068861777111600814446666496521131094828441630750153097517036318120425909172544422621169531350352176392960059084090664570466148089344731119616 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogUp - q11EdgeS003G014082P06LogDown) / q11EdgeS003G014082P06LogDown)) + ((q11EdgeS003G014082P06LogK : Rat) * L2.hi)) = N3.frac (42011291739974350974307829994420916256617634108811441916738501348989456668429524032178733404274303888046908663059517736270285899281778490509064292784701057840439709691296288819) (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (734946332142 : Int) * 62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 ≤ (42011291739915758068995931310663374244257857111661634947581229962862056248757711884221377093235555612594738816115069424701389571978166650551012227891060065142010379748550438861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26788088357549401092542143627737489347202973123184522130577929173676979232120041088749149252453572493893467007068888738636106236530831999552504509248491702416598608497277403136 rfl
  have hInt115 : (42011291739915758068995931310663374244257857111661634947581229962862056248757711884221377093235555612594738816115069424701389571978166650551012227891060065142010379748550438861 : Int) * 1099511627776 < ((734946332142 : Int)+1) * 62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36062628416931498714467010585744223382464054587024910039731348184735836385211004213699326541944041233018635468741330156509767815080157887957063775782514505583401391502722596863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogK : Rat) * L2.lo))) = N3.frac (734946332142) 1099511627776 := root129_rdn_cert (734946332142 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((734946332144 : Int)-1) * 62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 < (42011291739974350974307829994420916256617634108811441916738501348989456668429524032178733404274303888046908663059517736270285899281778490509064292784701057840439709691296288819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28360952278679260044979859540660893702081518595275578667794512163963870119072786770141347209984049612096507430670683048872559301264067541408128417428048738266064978886518636543 rfl
  have hInt119 : (42011291739974350974307829994420916256617634108811441916738501348989456668429524032178733404274303888046908663059517736270285899281778490509064292784701057840439709691296288819 : Int) * 1099511627776 ≤ (734946332144 : Int) * 62850716774480899807009154213481712729667027710209432170309277358412815617331045302448475794397613726912102475810218895145874051610989887509568285031006208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34489764495801639762029294672820819027585509114933853502514765194448945498258258532307128584413564114815595045139535846273314750346922346101439867602957469733935021113481363456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogUp - q11EdgeS003G014082P06LogDown) / q11EdgeS003G014082P06LogDown)) + ((q11EdgeS003G014082P06LogK : Rat) * L2.hi))) = N3.frac (734946332144) 1099511627776 := root129_rup_cert (734946332144 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082P06LogPositive.lo = N3.frac (367473166071) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G014082P06LogPositive.hi = N3.frac (45934145759) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (734946332142 : Int) * 549755813888 = (367473166071 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogK : Rat) * L2.lo))) = q11EdgeS003G014082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (734946332144 : Int) * 68719476736 = (45934145759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082P06LogY * q11EdgeS003G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P06LogY) * q11EdgeS003G014082P06LogP6) / ((1 : Rat) - (q11EdgeS003G014082P06LogY ^ 2))))) + ((q11EdgeS003G014082P06LogUp - q11EdgeS003G014082P06LogDown) / q11EdgeS003G014082P06LogDown)) + ((q11EdgeS003G014082P06LogK : Rat) * L2.hi))) = q11EdgeS003G014082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082P06LogValue : QI := ⟨((367473166071 : Rat) / 549755813888), ((45934145759 : Rat) / 68719476736)⟩
theorem q11EdgeS003G014082P06LogValue_exact : logI q11EdgeS003G014082P06LogArgument = q11EdgeS003G014082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P06LogArgument q11EdgeS003G014082P06LogK q11EdgeS003G014082P06LogPositive q11EdgeS003G014082P06LogValue q11EdgeS003G014082P06LogK_exact q11EdgeS003G014082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P06LogArgument = N3.frac (80260484241448060251859591235666086187521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (80260484241448060251859591235666086187521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80260484241448060251859591235666086187520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P06LogPositive.lo = N3.frac (367473166071) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G014082P06LogPositive.hi = N3.frac (45934145759) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G014082P06LogValue.lo = N3.frac (367473166071) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G014082P06LogValue.hi = N3.frac (45934145759) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (367473166071 : Int) * 549755813888 = (367473166071 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G014082P06LogPositive.lo = q11EdgeS003G014082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45934145759 : Int) * 68719476736 = (45934145759 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G014082P06LogPositive.hi = q11EdgeS003G014082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P06AtanMagnitude : Rat := ((278040505634442668289 : Rat) / 54350358490000000000)
def q11EdgeS003G014082P06AtanReduced : Rat := ((54350358490000000000 : Rat) / 278040505634442668289)
def q11EdgeS003G014082P06AtanRatio : Rat := ((-60639071674442668289 : Rat) / 1166512381027770673156)
def q11EdgeS003G014082P06AtanDown : Rat := ((-57156156667 : Rat) / 1099511627776)
def q11EdgeS003G014082P06AtanUp : Rat := ((-28578078333 : Rat) / 549755813888)
def q11EdgeS003G014082P06AtanIndex : Nat := 1
theorem q11EdgeS003G014082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P06AtanArgument = q11EdgeS003G014082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P06AtanArgument = N3.frac (278040505634442668289) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (278040505634442668289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278040505634442668289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P06AtanMagnitude = N3.frac (278040505634442668289) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (278040505634442668289 : Int) * 54350358490000000000 = (278040505634442668289 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P06AtanArgument = q11EdgeS003G014082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P06AtanMagnitude = q11EdgeS003G014082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P06AtanMagnitude = N3.frac (278040505634442668289) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (278040505634442668289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223690147144442668288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (278040505634442668289 : Int) = (54350358490000000000 : Int) * 1 * (278040505634442668289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P06AtanMagnitude) = N3.frac (54350358490000000000) (278040505634442668289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P06AtanReduced = N3.frac (54350358490000000000) (278040505634442668289) := rfl
  have hInt14 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 278040505634442668289 = (54350358490000000000 : Int) * 278040505634442668289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P06AtanMagnitude) = q11EdgeS003G014082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P06AtanIndex_exact : atIdx q11EdgeS003G014082P06AtanReduced = q11EdgeS003G014082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P06AtanReduced = N3.frac (54350358490000000000) (278040505634442668289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (278040505634442668289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278040505634442668288 rfl
  have hInt12 : (1 : Int) * 278040505634442668289 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156762362285557331711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (278040505634442668289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278040505634442668288 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54350358490000000000 : Int) * 8 < (3 : Int) * 278040505634442668289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399318648983328004866 rfl
  have hBridge25 : q11EdgeS003G014082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P06AtanIndex]
theorem q11EdgeS003G014082P06AtanRatio_exact : (q11EdgeS003G014082P06AtanReduced - (q11EdgeS003G014082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P06AtanReduced * ((q11EdgeS003G014082P06AtanIndex : Rat) / 4)) = q11EdgeS003G014082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P06AtanReduced = N3.frac (54350358490000000000) (278040505634442668289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1112162022537770673156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 4 - (1 : Int) * 278040505634442668289) * (1112162022537770673156 : Int) = (-60639071674442668289 : Int) * 278040505634442668289 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P06AtanReduced - ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-60639071674442668289) (1112162022537770673156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (1 : Int) * (278040505634442668289 : Int) = (13587589622500000000 : Int) * 278040505634442668289 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P06AtanReduced * ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (13587589622500000000) (278040505634442668289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 278040505634442668289 + (13587589622500000000 : Int) * 1) * (278040505634442668289 : Int) = (291628095256942668289 : Int) * 1 * 278040505634442668289 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P06AtanReduced * ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (291628095256942668289) (278040505634442668289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1112162022537770673156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (278040505634442668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1166512381027770673156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291628095256942668289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-60639071674442668289 : Int) * 278040505634442668289 * (1166512381027770673156 : Int) = (-60639071674442668289 : Int) * 1112162022537770673156 * (291628095256942668289 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P06AtanReduced - ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P06AtanReduced * ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-60639071674442668289) (1166512381027770673156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P06AtanRatio = N3.frac (-60639071674442668289) (1166512381027770673156) := rfl
  have hInt35 : (1166512381027770673156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1166512381027770673156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-60639071674442668289 : Int) * 1166512381027770673156 = (-60639071674442668289 : Int) * 1166512381027770673156 := rfl
  have hBridge38 : ((q11EdgeS003G014082P06AtanReduced - ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P06AtanReduced * ((q11EdgeS003G014082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P06AtanDown_exact : rdn q11EdgeS003G014082P06AtanRatio = q11EdgeS003G014082P06AtanDown := by
  have hBridge1 : q11EdgeS003G014082P06AtanRatio = N3.frac (-60639071674442668289) (1166512381027770673156) := rfl
  have hInt2 : 0 < (1166512381027770673156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57156156667 : Int) * 1166512381027770673156 ≤ (-60639071674442668289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426466924625180535788 rfl
  have hInt4 : (-60639071674442668289 : Int) * 1099511627776 < ((-57156156667 : Int)+1) * 1166512381027770673156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740045456402590137367 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P06AtanRatio) = N3.frac (-57156156667) 1099511627776 := root129_rdn_cert (-57156156667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57156156667 : Int) * 1099511627776 = (-57156156667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P06AtanRatio) = q11EdgeS003G014082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P06AtanUp_exact : rup q11EdgeS003G014082P06AtanRatio = q11EdgeS003G014082P06AtanUp := by
  have hBridge1 : q11EdgeS003G014082P06AtanRatio = N3.frac (-60639071674442668289) (1166512381027770673156) := rfl
  have hInt2 : 0 < (1166512381027770673156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57156156666 : Int)-1) * 1166512381027770673156 < (-60639071674442668289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426466924625180535787 rfl
  have hInt4 : (-60639071674442668289 : Int) * 1099511627776 ≤ (-57156156666 : Int) * 1166512381027770673156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740045456402590137368 rfl
  have hBridge5 : (rup q11EdgeS003G014082P06AtanRatio) = N3.frac (-57156156666) 1099511627776 := root129_rup_cert (-57156156666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P06AtanUp = N3.frac (-28578078333) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57156156666 : Int) * 549755813888 = (-28578078333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P06AtanRatio) = q11EdgeS003G014082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P06AtanH0 : Rat := ((8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G014082P06AtanH1 : Rat := ((2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G014082P06AtanH2 : Rat := ((1222066608525075347108006822864086152892467148333905420290790164864888440813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G014082P06AtanH3 : Rat := ((144385234445574059405820845549628691417655318855119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G014082P06AtanH4 : Rat := ((13268782579556437084827935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P06AtanP1 : Rat := ((3266826244942648548889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082P06AtanP2 : Rat := ((10672153714646085573646790772554537423134321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082P06AtanP3 : Rat := ((34864071845068009736490614434360462236755662529450537068782319369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082P06AtanP4 : Rat := ((113894864909034242905130263903472174358922227035049445838833254032228076971407608131041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082P06AtanP5 : Rat := ((372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082P06AtanP6 : Rat := ((1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082P06AtanH6_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 6 0 = q11EdgeS003G014082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P06AtanH5_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 5 1 = q11EdgeS003G014082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3266826244942648548889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH6)) = q11EdgeS003G014082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P06AtanDown ^ 2) 5 0 q11EdgeS003G014082P06AtanH6 q11EdgeS003G014082P06AtanH5 q11EdgeS003G014082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1201e68519a85f84 : q11EdgeS003G014082P06AtanH4 = N3.frac (13268782579556437084827935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanH4_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 4 2 = q11EdgeS003G014082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH4 = N3.frac (13268782579556437084827935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1201e68519a85f84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3266826244942648548889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3266826244942648548889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH5) = N3.frac (-3266826244942648548889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3266826244942648548889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268782579556437084827935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH5)) = N3.frac (13268782579556437084827935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268782579556437084827935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268782579556437084827935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH5)) = q11EdgeS003G014082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P06AtanDown ^ 2) 4 1 q11EdgeS003G014082P06AtanH5 q11EdgeS003G014082P06AtanH4 q11EdgeS003G014082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87217f2db5206e76 : q11EdgeS003G014082P06AtanH3 = N3.frac (144385234445574059405820845549628691417655318855119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanH3_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 3 3 = q11EdgeS003G014082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH3 = N3.frac (144385234445574059405820845549628691417655318855119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87217f2db5206e76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P06AtanH4 = N3.frac (13268782579556437084827935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1201e68519a85f84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3266826244942648548889 : Int) * (13268782579556437084827935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43346807169332785191993269897618218326000414215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH4) = N3.frac (-43346807169332785191993269897618218326000414215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43346807169332785191993269897618218326000414215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144385234445574059405820845549628691417655318855119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH4)) = N3.frac (144385234445574059405820845549628691417655318855119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144385234445574059405820845549628691417655318855119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144385234445574059405820845549628691417655318855119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH4)) = q11EdgeS003G014082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P06AtanDown ^ 2) 3 2 q11EdgeS003G014082P06AtanH4 q11EdgeS003G014082P06AtanH3 q11EdgeS003G014082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77eb16da648fcc5b : q11EdgeS003G014082P06AtanH2 = N3.frac (1222066608525075347108006822864086152892467148333905420290790164864888440813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanH2_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 2 4 = q11EdgeS003G014082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH2 = N3.frac (1222066608525075347108006822864086152892467148333905420290790164864888440813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77eb16da648fcc5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P06AtanH3 = N3.frac (144385234445574059405820845549628691417655318855119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87217f2db5206e76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3266826244942648548889 : Int) * (144385234445574059405820845549628691417655318855119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-471681473268998658643669030151275715195838440179703537496586526179412791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH3) = N3.frac (-471681473268998658643669030151275715195838440179703537496586526179412791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-471681473268998658643669030151275715195838440179703537496586526179412791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222066608525075347108006822864086152892467148333905420290790164864888440813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH3)) = N3.frac (1222066608525075347108006822864086152892467148333905420290790164864888440813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222066608525075347108006822864086152892467148333905420290790164864888440813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222066608525075347108006822864086152892467148333905420290790164864888440813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH3)) = q11EdgeS003G014082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P06AtanDown ^ 2) 2 3 q11EdgeS003G014082P06AtanH3 q11EdgeS003G014082P06AtanH2 q11EdgeS003G014082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_148b3e923a35abae : q11EdgeS003G014082P06AtanH1 = N3.frac (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanH1_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 1 5 = q11EdgeS003G014082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH1 = N3.frac (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_148b3e923a35abae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P06AtanH2 = N3.frac (1222066608525075347108006822864086152892467148333905420290790164864888440813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77eb16da648fcc5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3266826244942648548889 : Int) * (1222066608525075347108006822864086152892467148333905420290790164864888440813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3992279269797769591181710103984206503672050268982205849455863280552989277901229257851244213406757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH2) = N3.frac (-3992279269797769591181710103984206503672050268982205849455863280552989277901229257851244213406757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3992279269797769591181710103984206503672050268982205849455863280552989277901229257851244213406757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH2)) = N3.frac (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH2)) = q11EdgeS003G014082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P06AtanDown ^ 2) 1 4 q11EdgeS003G014082P06AtanH2 q11EdgeS003G014082P06AtanH1 q11EdgeS003G014082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f81eb967a0a1dc73 : q11EdgeS003G014082P06AtanH0 = N3.frac (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanH0_exact : hsum (-q11EdgeS003G014082P06AtanDown ^ 2) 0 6 = q11EdgeS003G014082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge8 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (-3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P06AtanH0 = N3.frac (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f81eb967a0a1dc73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P06AtanH1 = N3.frac (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_148b3e923a35abae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3266826244942648548889 : Int) * (2463072747218853375575068360521848485862451673052951743439377193754110793998738606018669966198338523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8046430693817540169890516757235125674940016869689252258388567464982273562352990515279209956211247121411268100668737550947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH1) = N3.frac (-8046430693817540169890516757235125674940016869689252258388567464982273562352990515279209956211247121411268100668737550947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8046430693817540169890516757235125674940016869689252258388567464982273562352990515279209956211247121411268100668737550947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH1)) = N3.frac (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P06AtanDown ^ 2)) * q11EdgeS003G014082P06AtanH1)) = q11EdgeS003G014082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P06AtanDown ^ 2) 0 5 q11EdgeS003G014082P06AtanH1 q11EdgeS003G014082P06AtanH0 q11EdgeS003G014082P06AtanH1_exact hBridge33
theorem q11EdgeS003G014082P06AtanP0_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07b6be169991df14 : q11EdgeS003G014082P06AtanP1 = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanP1_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP1 = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07b6be169991df14
  have hBridge2 : q11EdgeS003G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge10 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3266826244942648548889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06AtanP0 * (q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3266826244942648548889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3266826244942648548889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P06AtanP0 * (q11EdgeS003G014082P06AtanDown ^ 2)) = q11EdgeS003G014082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06AtanDown ^ 2) 0 q11EdgeS003G014082P06AtanP0 q11EdgeS003G014082P06AtanP1 q11EdgeS003G014082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_75cf539e4c119a8a : q11EdgeS003G014082P06AtanP2 = N3.frac (10672153714646085573646790772554537423134321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanP2_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP2 = N3.frac (10672153714646085573646790772554537423134321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75cf539e4c119a8a
  have hBridge2 : q11EdgeS003G014082P06AtanP1 = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07b6be169991df14
  have hBridge3 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge10 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3266826244942648548889 : Int) * (3266826244942648548889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10672153714646085573646790772554537423134321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06AtanP1 * (q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (10672153714646085573646790772554537423134321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10672153714646085573646790772554537423134321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10672153714646085573646790772554537423134321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P06AtanP1 * (q11EdgeS003G014082P06AtanDown ^ 2)) = q11EdgeS003G014082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06AtanDown ^ 2) 1 q11EdgeS003G014082P06AtanP1 q11EdgeS003G014082P06AtanP2 q11EdgeS003G014082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f94bfaf1111a6a9 : q11EdgeS003G014082P06AtanP3 = N3.frac (34864071845068009736490614434360462236755662529450537068782319369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanP3_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP3 = N3.frac (34864071845068009736490614434360462236755662529450537068782319369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f94bfaf1111a6a9
  have hBridge2 : q11EdgeS003G014082P06AtanP2 = N3.frac (10672153714646085573646790772554537423134321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75cf539e4c119a8a
  have hBridge3 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge10 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10672153714646085573646790772554537423134321 : Int) * (3266826244942648548889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34864071845068009736490614434360462236755662529450537068782319369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06AtanP2 * (q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (34864071845068009736490614434360462236755662529450537068782319369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34864071845068009736490614434360462236755662529450537068782319369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34864071845068009736490614434360462236755662529450537068782319369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P06AtanP2 * (q11EdgeS003G014082P06AtanDown ^ 2)) = q11EdgeS003G014082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06AtanDown ^ 2) 2 q11EdgeS003G014082P06AtanP2 q11EdgeS003G014082P06AtanP3 q11EdgeS003G014082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0de429f1fd54988f : q11EdgeS003G014082P06AtanP4 = N3.frac (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanP4_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP4 = N3.frac (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0de429f1fd54988f
  have hBridge2 : q11EdgeS003G014082P06AtanP3 = N3.frac (34864071845068009736490614434360462236755662529450537068782319369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f94bfaf1111a6a9
  have hBridge3 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge10 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34864071845068009736490614434360462236755662529450537068782319369 : Int) * (3266826244942648548889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06AtanP3 * (q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P06AtanP3 * (q11EdgeS003G014082P06AtanDown ^ 2)) = q11EdgeS003G014082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06AtanDown ^ 2) 3 q11EdgeS003G014082P06AtanP3 q11EdgeS003G014082P06AtanP4 q11EdgeS003G014082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e7964b0b89f1f1f8 : q11EdgeS003G014082P06AtanP5 = N3.frac (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanP5_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP5 = N3.frac (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7964b0b89f1f1f8
  have hBridge2 : q11EdgeS003G014082P06AtanP4 = N3.frac (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0de429f1fd54988f
  have hBridge3 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge10 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113894864909034242905130263903472174358922227035049445838833254032228076971407608131041 : Int) * (3266826244942648548889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06AtanP4 * (q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P06AtanP4 * (q11EdgeS003G014082P06AtanDown ^ 2)) = q11EdgeS003G014082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06AtanDown ^ 2) 4 q11EdgeS003G014082P06AtanP4 q11EdgeS003G014082P06AtanP5 q11EdgeS003G014082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df7191b65a492123 : q11EdgeS003G014082P06AtanP6 = N3.frac (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanP6_exact : (q11EdgeS003G014082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P06AtanP6 = N3.frac (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df7191b65a492123
  have hBridge2 : q11EdgeS003G014082P06AtanP5 = N3.frac (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7964b0b89f1f1f8
  have hBridge3 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57156156667 : Int) * (-57156156667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3266826244942648548889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P06AtanDown ^ 2) = (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanDown) := pow_two q11EdgeS003G014082P06AtanDown
  have hBridge10 : (q11EdgeS003G014082P06AtanDown ^ 2) = N3.frac (3266826244942648548889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372074733849030566549560164419440568881596668761053468668554633674741269922164116660332909588464156006963449 : Int) * (3266826244942648548889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P06AtanP5 * (q11EdgeS003G014082P06AtanDown ^ 2)) = N3.frac (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P06AtanP5 * (q11EdgeS003G014082P06AtanDown ^ 2)) = q11EdgeS003G014082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P06AtanDown ^ 2) 5 q11EdgeS003G014082P06AtanP5 q11EdgeS003G014082P06AtanP6 q11EdgeS003G014082P06AtanP5_exact hBridge19
def q11EdgeS003G014082P06AtanSeries : QI := ⟨((-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683 : Rat) / (45045 * 2 ^ 520)), ((-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G014082P06AtanShifted : QI := ⟨((2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G014082P06AtanPositive : QI := ⟨((20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G014082P06AtanValue : QI := ⟨((757428346991 : Rat) / 549755813888), ((47339271687 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_383110dab3e744e1 : q11EdgeS003G014082P06AtanSeries.lo = N3.frac (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8698fbdfd1207d46 : q11EdgeS003G014082P06AtanSeries.hi = N3.frac (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanSeries_exact : atser q11EdgeS003G014082P06AtanRatio = q11EdgeS003G014082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P06AtanRatio q11EdgeS003G014082P06AtanDown q11EdgeS003G014082P06AtanUp q11EdgeS003G014082P06AtanH0 q11EdgeS003G014082P06AtanP6 q11EdgeS003G014082P06AtanSeries
    q11EdgeS003G014082P06AtanDown_exact q11EdgeS003G014082P06AtanUp_exact q11EdgeS003G014082P06AtanH0_exact q11EdgeS003G014082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P06AtanDown = N3.frac (-57156156667) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P06AtanUp = N3.frac (-28578078333) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082P06AtanH0 = N3.frac (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f81eb967a0a1dc73
  have hBridge7 : q11EdgeS003G014082P06AtanP6 = N3.frac (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df7191b65a492123
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57156156667 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57156156666 rfl
  have hBridge11 : q11EdgeS003G014082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-57156156667 : Int) * (8939449396877320722987869414233201018877490555283570219699846102948361736726001748876441939159466338803993222784901326996893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-510944570244638803822300372580450357107865874657600564088260013575905974035299563611297906700127740356793938046700054287970612930235631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanH0) = N3.frac (-510944570244638803822300372580450357107865874657600564088260013575905974035299563611297906700127740356793938046700054287970612930235631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P06AtanDown) = N3.frac (57156156667) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57156156667) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57156156667 : Int) * (1215503505618063896703341224939731906911875627528998185998649464555803992830125405285702249368843270628075412776109763779112558161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) = N3.frac (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) / (13 : Rat)) = N3.frac (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-510944570244638803822300372580450357107865874657600564088260013575905974035299563611297906700127740356793938046700054287970612930235631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanH0) - (((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) / (13 : Rat))) = N3.frac (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-510944570244638803822300372580450357107865874657600564088260013575905974035299563611297906700127740356793938046700054287970612930235631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (69473508796393774745192675875015004504433823529866358404497614646567196578342792381766467660039907844586957781322023053347319356477265409387 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8030023083688377424675838073374755140719884116066295433554911069162902022105516347792853541367126627325529947991244620265419313048093336536879640632046678915773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanH0) + (((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) / (13 : Rat))) = N3.frac (-8030023083688377424675838073374755140719884116066295433554911069162902022105516347792853541367126627325529947991244620265419313048093336536879640632046678915773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28578078333 : Int) * 1099511627776 - (-57156156667 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082P06AtanUp - q11EdgeS003G014082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8030023083688377424675838073374755140719884116066295433554911069162902022105516347792853541367126627325529947991244620265419313048093336536879640632046678915773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanH0) + (((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P06AtanUp - q11EdgeS003G014082P06AtanDown)) = N3.frac (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P06AtanSeries.lo = N3.frac (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_383110dab3e744e1
  have hBridge53 : q11EdgeS003G014082P06AtanSeries.hi = N3.frac (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8698fbdfd1207d46
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanH0) - (((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) / (13 : Rat))) = q11EdgeS003G014082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P06AtanDown * q11EdgeS003G014082P06AtanH0) + (((-q11EdgeS003G014082P06AtanDown) * q11EdgeS003G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P06AtanUp - q11EdgeS003G014082P06AtanDown)) = q11EdgeS003G014082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_56dd14c07316d6a2 : q11EdgeS003G014082P06AtanShifted.lo = N3.frac (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e035587ce85d7822 : q11EdgeS003G014082P06AtanShifted.hi = N3.frac (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanShifted_exact : atanS q11EdgeS003G014082P06AtanReduced = q11EdgeS003G014082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P06AtanReduced q11EdgeS003G014082P06AtanRatio q11EdgeS003G014082P06AtanIndex q11EdgeS003G014082P06AtanSeries q11EdgeS003G014082P06AtanShifted
    q11EdgeS003G014082P06AtanIndex_exact q11EdgeS003G014082P06AtanRatio_exact q11EdgeS003G014082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P06AtanSeries.lo = N3.frac (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_383110dab3e744e1
  have hBridge9 : q11EdgeS003G014082P06AtanSeries.hi = N3.frac (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8698fbdfd1207d46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8030023083688377906127254032383614124905127929920276649281308131136765765273985848503525829282677832967150832067805983253036737609713096233802781019495965967683 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P06AtanSeries.lo) = N3.frac (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8030023083547758261226854203312171093503850939823849830218567443672451296859191477817717199008807438913034952150350216153055551719767882472406099820424837937853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P06AtanSeries.hi) = N3.frac (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P06AtanShifted.lo = N3.frac (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dd14c07316d6a2
  have hBridge21 : q11EdgeS003G014082P06AtanShifted.hi = N3.frac (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e035587ce85d7822
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P06AtanSeries.lo) = q11EdgeS003G014082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P06AtanSeries.hi) = q11EdgeS003G014082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6b9822df14d07e79 : q11EdgeS003G014082P06AtanPositive.lo = N3.frac (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8fb3c2e1d3f6943 : q11EdgeS003G014082P06AtanPositive.hi = N3.frac (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P06AtanPositive_exact : atanP q11EdgeS003G014082P06AtanMagnitude = q11EdgeS003G014082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P06AtanMagnitude q11EdgeS003G014082P06AtanReduced q11EdgeS003G014082P06AtanShifted q11EdgeS003G014082P06AtanPositive
    q11EdgeS003G014082P06AtanReduced_exact q11EdgeS003G014082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P06AtanMagnitude = N3.frac (278040505634442668289) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (278040505634442668289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223690147144442668288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P06AtanShifted.lo = N3.frac (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56dd14c07316d6a2
  have hBridge24 : q11EdgeS003G014082P06AtanShifted.hi = N3.frac (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e035587ce85d7822
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2846404768919618366127200695818321526392516396896005686015761340339764637277489989969209401413654754222159759123947507974163073588313610564995513269855536054836667900897379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P06AtanShifted.hi) = N3.frac (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2846404768906207831725342877246083906419082262260934105459402774002248838653358980180236411094401041480119451227233203285811108805925450907357073981857492589187311335004847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P06AtanShifted.lo) = N3.frac (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P06AtanPositive.lo = N3.frac (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b9822df14d07e79
  have hBridge46 : q11EdgeS003G014082P06AtanPositive.hi = N3.frac (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8fb3c2e1d3f6943
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P06AtanShifted.hi) = q11EdgeS003G014082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P06AtanShifted.lo) = q11EdgeS003G014082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P06AtanValue_exact : atanI q11EdgeS003G014082P06AtanArgument = q11EdgeS003G014082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P06AtanArgument q11EdgeS003G014082P06AtanMagnitude q11EdgeS003G014082P06AtanPositive q11EdgeS003G014082P06AtanValue
    q11EdgeS003G014082P06AtanMagnitude_exact q11EdgeS003G014082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P06AtanArgument = N3.frac (278040505634442668289) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (278040505634442668289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278040505634442668289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P06AtanPositive.lo = N3.frac (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b9822df14d07e79
  have hBridge10 : q11EdgeS003G014082P06AtanPositive.hi = N3.frac (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8fb3c2e1d3f6943
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1514856693982 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3477569733286045883936180858769607652406611731455286436446232285430115363933518437631290972438044346883926111629786380212883204181330749453604443356847734472957197164899991552 rfl
  have hInt13 : (20314968209540878563845767932047076930536916417035920871872020986332852516907211662639396546286232597264517066873905586436066141871418484842108258708759408088648251831248632877 : Int) * 1099511627776 < ((1514856693982 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11267418259982125169538232130590312728753252364945698907781253682158919321971338094840399158443990929002242957022807959648135927929610003555113909169496457527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P06AtanPositive.lo) = N3.frac (1514856693982) 1099511627776 := root129_rdn_cert (1514856693982 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1514856693984 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3477620330612040197414550074544625352062262043967422750666354574385402351901034274919408899496735476138234537018364192838074602239371787847661613846383347613317128443444330495 rfl
  have hInt17 : (20314968209554289098321350690585655405777722616617792054334178873152373242252480102266314710035010592668915825425030067503848951997069616199051793657312155319341200159772885971 : Int) * 1099511627776 ≤ (1514856693984 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11267367662656130856059862914815295029097602052433562593561131393203632334003822257552281231385299799747934531634230147022944529871568965161056738679960844386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G014082P06AtanPositive.hi) = N3.frac (1514856693984) 1099511627776 := root129_rup_cert (1514856693984 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P06AtanValue.lo = N3.frac (757428346991) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082P06AtanValue.hi = N3.frac (47339271687) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1514856693982 : Int) * 549755813888 = (757428346991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P06AtanPositive.lo) = q11EdgeS003G014082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1514856693984 : Int) * 34359738368 = (47339271687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P06AtanPositive.hi) = q11EdgeS003G014082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P06 : EV := ⟨⟨((-597601095001 : Rat) / 1099511627776), ((-298800547499 : Rat) / 549755813888)⟩, ⟨((367473166071 : Rat) / 1099511627776), ((45934145759 : Rat) / 137438953472)⟩, ⟨((757428346991 : Rat) / 549755813888), ((47339271687 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G014082P06AtU_exact : edge q11EdgeS003G014082P06U q11EdgeS003G014082Y = q11EdgeS003G014082P06 := by
  refine q11Edge082_exact q11EdgeS003G014082P06U q11EdgeS003G014082Y q11EdgeS003G014082P06LogArgument q11EdgeS003G014082P06AtanArgument q11EdgeS003G014082P06LogValue q11EdgeS003G014082P06AtanValue q11EdgeS003G014082P06
    q11EdgeS003G014082P06LogArgument_exact q11EdgeS003G014082P06AtanArgument_exact q11EdgeS003G014082P06LogValue_exact q11EdgeS003G014082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P06U = N3.frac (278040505634442668289) (202816461802779805000) := rfl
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
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (278040505634442668289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278040505634442668289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P06LogValue.lo = N3.frac (367473166071) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G014082P06LogValue.hi = N3.frac (45934145759) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (367473166071 : Int) * (1099511627776 : Int) = (367473166071 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) = N3.frac (367473166071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (45934145759 : Int) * (137438953472 : Int) = (45934145759 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) = N3.frac (45934145759) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P06AtanValue.lo = N3.frac (757428346991) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082P06AtanValue.hi = N3.frac (47339271687) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((367473166071 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-732038461705 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) - (1 : Rat)) = N3.frac (-732038461705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44599811611308670175449972736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (278040505634442668289 : Int) * (-732038461705 : Int) * (44599811611308670175449972736000 : Int) = (-40707268807263559191859028874549 : Int) * 202816461802779805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) - (1 : Rat))) = N3.frac (-40707268807263559191859028874549) (44599811611308670175449972736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (757428346991 : Int) * (174218014106674492872851456 : Int) = (64322659671014004380609375 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.lo) = N3.frac (64322659671014004380609375) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44599811611308670175449972736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44599811611308670175449972736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-40707268807263559191859028874549 : Int) * 174218014106674492872851456 + (64322659671014004380609375 : Int) * 44599811611308670175449972736000) * (44599811611308670175449972736000 : Int) = (-24240667931483974070423028874549 : Int) * 44599811611308670175449972736000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.lo)) = N3.frac (-24240667931483974070423028874549) (44599811611308670175449972736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((45934145759 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-91504807713 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) - (1 : Rat)) = N3.frac (-91504807713) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27874882257067918859656232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (278040505634442668289 : Int) * (-91504807713 : Int) * (27874882257067918859656232960000 : Int) = (-25442043004504969431707587713057 : Int) * 202816461802779805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) - (1 : Rat))) = N3.frac (-25442043004504969431707587713057) (27874882257067918859656232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10888625881667155804553216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (47339271687 : Int) * (10888625881667155804553216 : Int) = (4020166229443682925984375 : Int) * 40563292360555961 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.hi) = N3.frac (4020166229443682925984375) (10888625881667155804553216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27874882257067918859656232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10888625881667155804553216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27874882257067918859656232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25442043004504969431707587713057 : Int) * 10888625881667155804553216 + (4020166229443682925984375 : Int) * 27874882257067918859656232960000) * (27874882257067918859656232960000 : Int) = (-15150417457129141141187587713057 : Int) * 27874882257067918859656232960000 * 10888625881667155804553216 := rfl
  have hBridge77 : ((q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.hi)) = N3.frac (-15150417457129141141187587713057) (27874882257067918859656232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44599811611308670175449972736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-597601095001 : Int) * 44599811611308670175449972736000 ≤ (-24240667931483974070423028874549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32948322025853560157575604862976 rfl
  have hInt80 : (-24240667931483974070423028874549 : Int) * 1099511627776 < ((-597601095001 : Int)+1) * 44599811611308670175449972736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11651489585455110017874367873023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.lo))) = N3.frac (-597601095001) 1099511627776 := root129_rdn_cert (-597601095001 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27874882257067918859656232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-597601094998 : Int)-1) * 27874882257067918859656232960000 < (-15150417457129141141187587713057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17996245652633417461355687968767 rfl
  have hInt84 : (-15150417457129141141187587713057 : Int) * 1099511627776 ≤ (-597601094998 : Int) * 27874882257067918859656232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9878636604434501398300544991232 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.hi))) = N3.frac (-597601094998) 1099511627776 := root129_rup_cert (-597601094998 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P06.g.lo = N3.frac (-597601095001) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-597601095001 : Int) * 1099511627776 = (-597601095001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.lo))) = q11EdgeS003G014082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P06.g.hi = N3.frac (-298800547499) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-597601094998 : Int) * 549755813888 = (-298800547499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P06AtanValue.hi))) = q11EdgeS003G014082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P06.l.lo = N3.frac (367473166071) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (367473166071 : Int) * 1099511627776 = (367473166071 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.lo) = q11EdgeS003G014082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P06.l.hi = N3.frac (45934145759) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (45934145759 : Int) * 137438953472 = (45934145759 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P06LogValue.hi) = q11EdgeS003G014082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P06.a.lo = N3.frac (757428346991) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (757428346991 : Int) * 549755813888 = (757428346991 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082P06AtanValue.lo = q11EdgeS003G014082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P06.a.hi = N3.frac (47339271687) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (47339271687 : Int) * 34359738368 = (47339271687 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G014082P06AtanValue.hi = q11EdgeS003G014082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P06_exact : edge (q11EdgeS003G014082X - pinnedEdge 6) q11EdgeS003G014082Y = q11EdgeS003G014082P06 := by
  rw [q11EdgeS003G014082P06U_exact]
  exact q11EdgeS003G014082P06AtU_exact

end Li2Lean.P0.Q11Data
end
