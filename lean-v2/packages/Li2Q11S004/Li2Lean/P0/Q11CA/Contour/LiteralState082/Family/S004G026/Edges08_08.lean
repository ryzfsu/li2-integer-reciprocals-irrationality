/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082P08U : Rat := ((4360317664654100188031 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082P08LogArgument : Rat := ((45635153791841826512544928415150189555656961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082P08AtanArgument : Rat := ((4360317664654100188031 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082P08U_exact : q11EdgeS004G026082X - pinnedEdge 8 = q11EdgeS004G026082P08U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (40 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (4360317664654100188031 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 8) = N3.frac (4360317664654100188031) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P08U = N3.frac (4360317664654100188031) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4360317664654100188031 : Int) * 6015342333485144845000 = (4360317664654100188031 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 8) = q11EdgeS004G026082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P08LogArgument_exact : q11EdgeS004G026082P08U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P08LogArgument := by
  have hBridge1 : q11EdgeS004G026082P08U = N3.frac (4360317664654100188031) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4360317664654100188031 : Int) * (4360317664654100188031 : Int) * (36184343389018507536765812290630074025000000 : Int) = (19012370136694586104222428415150189555656961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082P08U * q11EdgeS004G026082P08U) = N3.frac (19012370136694586104222428415150189555656961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08U ^ 2) = (q11EdgeS004G026082P08U * q11EdgeS004G026082P08U) := pow_two q11EdgeS004G026082P08U
  have hBridge8 : (q11EdgeS004G026082P08U ^ 2) = N3.frac (19012370136694586104222428415150189555656961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19012370136694586104222428415150189555656961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (45635153791841826512544928415150189555656961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P08U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P08LogArgument = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45635153791841826512544928415150189555656961 : Int) * 36184343389018507536765812290630074025000000 = (45635153791841826512544928415150189555656961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P08U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P08AtanArgument_exact : q11EdgeS004G026082P08U / q11EdgeS004G026082Y = q11EdgeS004G026082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P08U = N3.frac (4360317664654100188031) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4360317664654100188031 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (4360317664654100188031 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P08U / q11EdgeS004G026082Y) = N3.frac (4360317664654100188031) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P08AtanArgument = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4360317664654100188031 : Int) * 5159727091150000000000 = (4360317664654100188031 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P08U / q11EdgeS004G026082Y) = q11EdgeS004G026082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P08LogK : Int := 0
def q11EdgeS004G026082P08LogDown : Rat := ((1386687653553 : Rat) / 1099511627776)
def q11EdgeS004G026082P08LogUp : Rat := ((693343826777 : Rat) / 549755813888)
def q11EdgeS004G026082P08LogY : Rat := ((287176025777 : Rat) / 2486199281329)
theorem q11EdgeS004G026082P08LogK_exact : logRed q11EdgeS004G026082P08LogArgument = q11EdgeS004G026082P08LogK := by
  have hBridge1 : q11EdgeS004G026082P08LogArgument = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5027954841451067939970520616348855358791359 : Int) * 45635153791841826512544928415150189555656961 + (6341181598384090359418007662216672784298567 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P08LogArgument.num = (45635153791841826512544928415150189555656961 : Int) ∧ q11EdgeS004G026082P08LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (-5027954841451067939970520616348855358791359) (6341181598384090359418007662216672784298567) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 45635153791841826512544928415150189555656961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (45635153791841826512544928415150189555656961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 45635153791841826512544928415150189555656961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72368686778037015073531624581260148050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45635153791841826512544928415150189555656961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (45635153791841826512544928415150189555656961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P08LogArgument / pow2z (1 : Int)) = N3.frac (45635153791841826512544928415150189555656961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (72368686778037015073531624581260148050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72368686778037015073531624581260148049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (45635153791841826512544928415150189555656961 : Int) * 3 ≤ (4 : Int) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152569285736622580756491713079590023533029117 rfl
  have hBridge42 : (q11EdgeS004G026082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (72368686778037015073531624581260148050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72368686778037015073531624581260148049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (45635153791841826512544928415150189555656961 : Int) * 3 < (2 : Int) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7831912180548550609428463917069727433029116 rfl
  have hBridge46 : (q11EdgeS004G026082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 45635153791841826512544928415150189555656961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G026082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G026082P08LogDown_exact : rdn (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK) = q11EdgeS004G026082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogArgument = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45635153791841826512544928415150189555656961 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (45635153791841826512544928415150189555656961 : Int) * 36184343389018507536765812290630074025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK) = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (36184343389018507536765812290630074025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1386687653553 : Int) * 36184343389018507536765812290630074025000000 ≤ (45635153791841826512544928415150189555656961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2023254081437402311315380193395077350348736 rfl
  have hInt18 : (45635153791841826512544928415150189555656961 : Int) * 1099511627776 < ((1386687653553 : Int)+1) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34161089307581105225450432097234996674651263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK)) = N3.frac (1386687653553) 1099511627776 := root129_rdn_cert (1386687653553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P08LogDown = N3.frac (1386687653553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1386687653553 : Int) * 1099511627776 = (1386687653553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK)) = q11EdgeS004G026082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P08LogUp_exact : rup (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK) = q11EdgeS004G026082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogArgument = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45635153791841826512544928415150189555656961 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (45635153791841826512544928415150189555656961 : Int) * 36184343389018507536765812290630074025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK) = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (36184343389018507536765812290630074025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1386687653554 : Int)-1) * 36184343389018507536765812290630074025000000 < (45635153791841826512544928415150189555656961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2023254081437402311315380193395077350348735 rfl
  have hInt18 : (45635153791841826512544928415150189555656961 : Int) * 1099511627776 ≤ (1386687653554 : Int) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34161089307581105225450432097234996674651264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK)) = N3.frac (1386687653554) 1099511627776 := root129_rup_cert (1386687653554 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P08LogUp = N3.frac (693343826777) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1386687653554 : Int) * 549755813888 = (693343826777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P08LogArgument / pow2z q11EdgeS004G026082P08LogK)) = q11EdgeS004G026082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P08LogY_exact : logCoordinate q11EdgeS004G026082P08LogDown = q11EdgeS004G026082P08LogY := by
  have hBridge1 : q11EdgeS004G026082P08LogDown = N3.frac (1386687653553) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1386687653553 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (287176025777 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P08LogDown - (1 : Rat)) = N3.frac (287176025777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1386687653553 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2486199281329 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P08LogDown + (1 : Rat)) = N3.frac (2486199281329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287176025777 : Int) * 1099511627776 * (2486199281329 : Int) = (287176025777 : Int) * 1099511627776 * (2486199281329 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P08LogDown - (1 : Rat)) / (q11EdgeS004G026082P08LogDown + (1 : Rat))) = N3.frac (287176025777) (2486199281329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P08LogDown = ((q11EdgeS004G026082P08LogDown - (1 : Rat)) / (q11EdgeS004G026082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P08LogDown = N3.frac (287176025777) (2486199281329) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt23 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287176025777 : Int) * 2486199281329 = (287176025777 : Int) * 2486199281329 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P08LogDown = q11EdgeS004G026082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P08LogH0 : Rat := ((31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508 : Rat) / 31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465)
def q11EdgeS004G026082P08LogH1 : Rat := ((1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867 : Rat) / 5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865)
def q11EdgeS004G026082P08LogH2 : Rat := ((165238454212973802713297199958067881392541805320422434512251319915480509682528 : Rat) / 818311884238332854009056710819660540183782533243488642283467261406213593380265)
def q11EdgeS004G026082P08LogH3 : Rat := ((3822180263679029485525788920738986279821699645047855 : Rat) / 26477500257300137924338057752455456375254965280406133)
def q11EdgeS004G026082P08LogH4 : Rat := ((68735286159318846484152212 : Rat) / 611937499781602772712617859)
def q11EdgeS004G026082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P08LogP1 : Rat := ((82470069781072168453729 : Rat) / 6181186866480836088006241)
def q11EdgeS004G026082P08LogP2 : Rat := ((6801312409694912862791040207612411634814005441 : Rat) / 38207071078355177379997197333990557540050454950081)
def q11EdgeS004G026082P08LogP3 : Rat := ((560904709030411564915027105153317337035826172558016854218189962739489 : Rat) / 236165045956228817895831662574216606113645752739823561986570638212471455521)
def q11EdgeS004G026082P08LogP4 : Rat := ((46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481 : Rat) / 1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561)
def q11EdgeS004G026082P08LogP5 : Rat := ((3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649 : Rat) / 9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201)
def q11EdgeS004G026082P08LogP6 : Rat := ((314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121 : Rat) / 55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441)
theorem q11EdgeS004G026082P08LogH6_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 6 0 = q11EdgeS004G026082P08LogH6 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P08LogH5_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 5 1 = q11EdgeS004G026082P08LogH5 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82470069781072168453729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6181186866480836088006241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH6)) = q11EdgeS004G026082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 5 0 q11EdgeS004G026082P08LogH6 q11EdgeS004G026082P08LogH5 q11EdgeS004G026082P08LogH6_exact hBridge32
theorem q11EdgeS004G026082P08LogH4_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 4 2 = q11EdgeS004G026082P08LogH4 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH4 = N3.frac (68735286159318846484152212) (611937499781602772712617859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67993055531289196968068651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82470069781072168453729 : Int) * (1 : Int) * (67993055531289196968068651 : Int) = (82470069781072168453729 : Int) * 6181186866480836088006241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH5) = N3.frac (82470069781072168453729) (67993055531289196968068651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67993055531289196968068651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (611937499781602772712617859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67993055531289196968068651 + (82470069781072168453729 : Int) * 9) * (611937499781602772712617859 : Int) = (68735286159318846484152212 : Int) * 9 * 67993055531289196968068651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH5)) = N3.frac (68735286159318846484152212) (611937499781602772712617859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611937499781602772712617859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611937499781602772712617859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68735286159318846484152212 : Int) * 611937499781602772712617859 = (68735286159318846484152212 : Int) * 611937499781602772712617859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH5)) = q11EdgeS004G026082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 4 1 q11EdgeS004G026082P08LogH5 q11EdgeS004G026082P08LogH4 q11EdgeS004G026082P08LogH5_exact hBridge32
theorem q11EdgeS004G026082P08LogH3_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 3 3 = q11EdgeS004G026082P08LogH3 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH3 = N3.frac (3822180263679029485525788920738986279821699645047855) (26477500257300137924338057752455456375254965280406133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P08LogH4 = N3.frac (68735286159318846484152212) (611937499781602772712617859) := rfl
  have hInt19 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (611937499781602772712617859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3782500036757162560619722536065065196464995040058019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82470069781072168453729 : Int) * (68735286159318846484152212 : Int) * (3782500036757162560619722536065065196464995040058019 : Int) = (5668603845980989272295197810560154765243514998548 : Int) * 6181186866480836088006241 * 611937499781602772712617859 := rfl
  have hBridge23 : ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH4) = N3.frac (5668603845980989272295197810560154765243514998548) (3782500036757162560619722536065065196464995040058019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3782500036757162560619722536065065196464995040058019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26477500257300137924338057752455456375254965280406133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3782500036757162560619722536065065196464995040058019 + (5668603845980989272295197810560154765243514998548 : Int) * 7) * (26477500257300137924338057752455456375254965280406133 : Int) = (3822180263679029485525788920738986279821699645047855 : Int) * 7 * 3782500036757162560619722536065065196464995040058019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH4)) = N3.frac (3822180263679029485525788920738986279821699645047855) (26477500257300137924338057752455456375254965280406133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26477500257300137924338057752455456375254965280406133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26477500257300137924338057752455456375254965280406133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3822180263679029485525788920738986279821699645047855 : Int) * 26477500257300137924338057752455456375254965280406133 = (3822180263679029485525788920738986279821699645047855 : Int) * 26477500257300137924338057752455456375254965280406133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH4)) = q11EdgeS004G026082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 3 2 q11EdgeS004G026082P08LogH4 q11EdgeS004G026082P08LogH3 q11EdgeS004G026082P08LogH4_exact hBridge32
theorem q11EdgeS004G026082P08LogH2_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 2 4 = q11EdgeS004G026082P08LogH2 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH2 = N3.frac (165238454212973802713297199958067881392541805320422434512251319915480509682528) (818311884238332854009056710819660540183782533243488642283467261406213593380265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P08LogH3 = N3.frac (3822180263679029485525788920738986279821699645047855) (26477500257300137924338057752455456375254965280406133) := rfl
  have hInt19 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26477500257300137924338057752455456375254965280406133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163662376847666570801811342163932108036756506648697728456693452281242718676053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82470069781072168453729 : Int) * (3822180263679029485525788920738986279821699645047855 : Int) * (163662376847666570801811342163932108036756506648697728456693452281242718676053 : Int) = (315215473061446382297171558827154671157059734344941211111573526847558201295 : Int) * 6181186866480836088006241 * 26477500257300137924338057752455456375254965280406133 := rfl
  have hBridge23 : ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH3) = N3.frac (315215473061446382297171558827154671157059734344941211111573526847558201295) (163662376847666570801811342163932108036756506648697728456693452281242718676053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163662376847666570801811342163932108036756506648697728456693452281242718676053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (818311884238332854009056710819660540183782533243488642283467261406213593380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163662376847666570801811342163932108036756506648697728456693452281242718676053 + (315215473061446382297171558827154671157059734344941211111573526847558201295 : Int) * 5) * (818311884238332854009056710819660540183782533243488642283467261406213593380265 : Int) = (165238454212973802713297199958067881392541805320422434512251319915480509682528 : Int) * 5 * 163662376847666570801811342163932108036756506648697728456693452281242718676053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH3)) = N3.frac (165238454212973802713297199958067881392541805320422434512251319915480509682528) (818311884238332854009056710819660540183782533243488642283467261406213593380265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (818311884238332854009056710819660540183782533243488642283467261406213593380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (818311884238332854009056710819660540183782533243488642283467261406213593380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165238454212973802713297199958067881392541805320422434512251319915480509682528 : Int) * 818311884238332854009056710819660540183782533243488642283467261406213593380265 = (165238454212973802713297199958067881392541805320422434512251319915480509682528 : Int) * 818311884238332854009056710819660540183782533243488642283467261406213593380265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH3)) = q11EdgeS004G026082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 2 3 q11EdgeS004G026082P08LogH3 q11EdgeS004G026082P08LogH2 q11EdgeS004G026082P08LogH3_exact hBridge32
theorem q11EdgeS004G026082P08LogH1_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 1 5 = q11EdgeS004G026082P08LogH1 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH1 = N3.frac (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867) (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P08LogH2 = N3.frac (165238454212973802713297199958067881392541805320422434512251319915480509682528) (818311884238332854009056710819660540183782533243488642283467261406213593380265) := rfl
  have hInt19 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (818311884238332854009056710819660540183782533243488642283467261406213593380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82470069781072168453729 : Int) * (165238454212973802713297199958067881392541805320422434512251319915480509682528 : Int) * (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) = (13627226849460447949027667702126372216005953220373473951986234085322863597728469847840192858447746912 : Int) * 6181186866480836088006241 * 818311884238332854009056710819660540183782533243488642283467261406213593380265 := rfl
  have hBridge23 : ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH2) = N3.frac (13627226849460447949027667702126372216005953220373473951986234085322863597728469847840192858447746912) (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 + (13627226849460447949027667702126372216005953220373473951986234085322863597728469847840192858447746912 : Int) * 3) * (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) = (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867 : Int) * 3 * 5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH2)) = N3.frac (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867) (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867 : Int) * 5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 = (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867 : Int) * 5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH2)) = q11EdgeS004G026082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 1 4 q11EdgeS004G026082P08LogH2 q11EdgeS004G026082P08LogH1 q11EdgeS004G026082P08LogH2_exact hBridge32
theorem q11EdgeS004G026082P08LogH0_exact : hsum (q11EdgeS004G026082P08LogY ^ 2) 0 6 = q11EdgeS004G026082P08LogH0 := by
  have hBridge1 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt2 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge6 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge8 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P08LogH0 = N3.frac (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508) (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P08LogH1 = N3.frac (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867) (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865) := rfl
  have hInt19 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82470069781072168453729 : Int) * (1699673450695850226656778567569048774317674350302714364439171601473010380884357404484945358871649824867 : Int) * (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) = (140172188083922494004290148034019469840188930127580581353906258482065820498426339417132675523562518795586741004162805043079043 : Int) * 6181186866480836088006241 * 5058138671539169336123252699600767206305005191247022671461556102163062551859886803911315498039606233865 := rfl
  have hBridge23 : ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH1) = N3.frac (140172188083922494004290148034019469840188930127580581353906258482065820498426339417132675523562518795586741004162805043079043) (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 + (140172188083922494004290148034019469840188930127580581353906258482065820498426339417132675523562518795586741004162805043079043 : Int) * 1) * (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) = (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508 : Int) * 1 * 31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH1)) = N3.frac (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508) (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508 : Int) * 31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 = (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508 : Int) * 31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P08LogY ^ 2) * q11EdgeS004G026082P08LogH1)) = q11EdgeS004G026082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 0 5 q11EdgeS004G026082P08LogH1 q11EdgeS004G026082P08LogH0 q11EdgeS004G026082P08LogH1_exact hBridge32
theorem q11EdgeS004G026082P08LogP0_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P08LogP0 := by
  have hBridge1 : q11EdgeS004G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P08LogP1_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P08LogP1 := by
  have hBridge1 : q11EdgeS004G026082P08LogP1 = N3.frac (82470069781072168453729) (6181186866480836088006241) := rfl
  have hBridge2 : q11EdgeS004G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt4 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge8 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge10 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82470069781072168453729 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 1 * 6181186866480836088006241 := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogP0 * (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82470069781072168453729 : Int) * 6181186866480836088006241 = (82470069781072168453729 : Int) * 6181186866480836088006241 := rfl
  have hBridge19 : (q11EdgeS004G026082P08LogP0 * (q11EdgeS004G026082P08LogY ^ 2)) = q11EdgeS004G026082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 0 q11EdgeS004G026082P08LogP0 q11EdgeS004G026082P08LogP1 q11EdgeS004G026082P08LogP0_exact hBridge19
theorem q11EdgeS004G026082P08LogP2_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P08LogP2 := by
  have hBridge1 : q11EdgeS004G026082P08LogP2 = N3.frac (6801312409694912862791040207612411634814005441) (38207071078355177379997197333990557540050454950081) := rfl
  have hBridge2 : q11EdgeS004G026082P08LogP1 = N3.frac (82470069781072168453729) (6181186866480836088006241) := rfl
  have hBridge3 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt4 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge8 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge10 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge9.trans hBridge8
  have hInt11 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38207071078355177379997197333990557540050454950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82470069781072168453729 : Int) * (82470069781072168453729 : Int) * (38207071078355177379997197333990557540050454950081 : Int) = (6801312409694912862791040207612411634814005441 : Int) * 6181186866480836088006241 * 6181186866480836088006241 := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogP1 * (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (6801312409694912862791040207612411634814005441) (38207071078355177379997197333990557540050454950081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38207071078355177379997197333990557540050454950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38207071078355177379997197333990557540050454950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6801312409694912862791040207612411634814005441 : Int) * 38207071078355177379997197333990557540050454950081 = (6801312409694912862791040207612411634814005441 : Int) * 38207071078355177379997197333990557540050454950081 := rfl
  have hBridge19 : (q11EdgeS004G026082P08LogP1 * (q11EdgeS004G026082P08LogY ^ 2)) = q11EdgeS004G026082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 1 q11EdgeS004G026082P08LogP1 q11EdgeS004G026082P08LogP2 q11EdgeS004G026082P08LogP1_exact hBridge19
theorem q11EdgeS004G026082P08LogP3_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P08LogP3 := by
  have hBridge1 : q11EdgeS004G026082P08LogP3 = N3.frac (560904709030411564915027105153317337035826172558016854218189962739489) (236165045956228817895831662574216606113645752739823561986570638212471455521) := rfl
  have hBridge2 : q11EdgeS004G026082P08LogP2 = N3.frac (6801312409694912862791040207612411634814005441) (38207071078355177379997197333990557540050454950081) := rfl
  have hBridge3 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt4 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge8 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge10 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge9.trans hBridge8
  have hInt11 : (38207071078355177379997197333990557540050454950081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236165045956228817895831662574216606113645752739823561986570638212471455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6801312409694912862791040207612411634814005441 : Int) * (82470069781072168453729 : Int) * (236165045956228817895831662574216606113645752739823561986570638212471455521 : Int) = (560904709030411564915027105153317337035826172558016854218189962739489 : Int) * 38207071078355177379997197333990557540050454950081 * 6181186866480836088006241 := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogP2 * (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (560904709030411564915027105153317337035826172558016854218189962739489) (236165045956228817895831662574216606113645752739823561986570638212471455521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (236165045956228817895831662574216606113645752739823561986570638212471455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236165045956228817895831662574216606113645752739823561986570638212471455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (560904709030411564915027105153317337035826172558016854218189962739489 : Int) * 236165045956228817895831662574216606113645752739823561986570638212471455521 = (560904709030411564915027105153317337035826172558016854218189962739489 : Int) * 236165045956228817895831662574216606113645752739823561986570638212471455521 := rfl
  have hBridge19 : (q11EdgeS004G026082P08LogP2 * (q11EdgeS004G026082P08LogY ^ 2)) = q11EdgeS004G026082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 2 q11EdgeS004G026082P08LogP2 q11EdgeS004G026082P08LogP3 q11EdgeS004G026082P08LogP2_exact hBridge19
theorem q11EdgeS004G026082P08LogP4_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P08LogP4 := by
  have hBridge1 : q11EdgeS004G026082P08LogP4 = N3.frac (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481) (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561) := rfl
  have hBridge2 : q11EdgeS004G026082P08LogP3 = N3.frac (560904709030411564915027105153317337035826172558016854218189962739489) (236165045956228817895831662574216606113645752739823561986570638212471455521) := rfl
  have hBridge3 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt4 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge8 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge10 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge9.trans hBridge8
  have hInt11 : (236165045956228817895831662574216606113645752739823561986570638212471455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (560904709030411564915027105153317337035826172558016854218189962739489 : Int) * (82470069781072168453729 : Int) * (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 : Int) = (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481 : Int) * 236165045956228817895831662574216606113645752739823561986570638212471455521 * 6181186866480836088006241 := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogP3 * (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481) (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481 : Int) * 1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 = (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481 : Int) * 1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 := rfl
  have hBridge19 : (q11EdgeS004G026082P08LogP3 * (q11EdgeS004G026082P08LogY ^ 2)) = q11EdgeS004G026082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 3 q11EdgeS004G026082P08LogP3 q11EdgeS004G026082P08LogP4 q11EdgeS004G026082P08LogP3_exact hBridge19
theorem q11EdgeS004G026082P08LogP5_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P08LogP5 := by
  have hBridge1 : q11EdgeS004G026082P08LogP5 = N3.frac (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649) (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201) := rfl
  have hBridge2 : q11EdgeS004G026082P08LogP4 = N3.frac (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481) (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561) := rfl
  have hBridge3 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt4 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge8 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge10 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge9.trans hBridge8
  have hInt11 : (1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46257850494270022235231736162976902102436718147534520757497770835551095335078006045977604481 : Int) * (82470069781072168453729 : Int) * (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 : Int) = (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649 : Int) * 1459780280386484656889827618932400348139972638166528909512714603798863651330414662023467676201906561 * 6181186866480836088006241 := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogP4 * (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649) (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649 : Int) * 9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 = (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649 : Int) * 9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 := rfl
  have hBridge19 : (q11EdgeS004G026082P08LogP4 * (q11EdgeS004G026082P08LogY ^ 2)) = q11EdgeS004G026082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 4 q11EdgeS004G026082P08LogP4 q11EdgeS004G026082P08LogP5 q11EdgeS004G026082P08LogP4_exact hBridge19
theorem q11EdgeS004G026082P08LogP6_exact : (q11EdgeS004G026082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P08LogP6 := by
  have hBridge1 : q11EdgeS004G026082P08LogP6 = N3.frac (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121) (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441) := rfl
  have hBridge2 : q11EdgeS004G026082P08LogP5 = N3.frac (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649) (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201) := rfl
  have hBridge3 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hInt4 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge8 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge10 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge9.trans hBridge8
  have hInt11 : (9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3814888158184852431938981603945801427784031890326076447089015099416563175779232850582017780741223005656557311559649 : Int) * (82470069781072168453729 : Int) * (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 : Int) = (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121 : Int) * 9023174697072651404447609786369824983802085934653538446625068791631726690603746924026708673467925078537491736699949466847201 * 6181186866480836088006241 := rfl
  have hBridge15 : (q11EdgeS004G026082P08LogP5 * (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121) (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121 : Int) * 55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 = (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121 : Int) * 55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 := rfl
  have hBridge19 : (q11EdgeS004G026082P08LogP5 * (q11EdgeS004G026082P08LogY ^ 2)) = q11EdgeS004G026082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08LogY ^ 2) 5 q11EdgeS004G026082P08LogP5 q11EdgeS004G026082P08LogP6 q11EdgeS004G026082P08LogP5_exact hBridge19
def q11EdgeS004G026082P08LogPositive : QI := ⟨((31892958439 : Rat) / 137438953472), ((255143667517 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082P08LogPositive_exact : logPos q11EdgeS004G026082P08LogArgument q11EdgeS004G026082P08LogK = q11EdgeS004G026082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P08LogArgument q11EdgeS004G026082P08LogK q11EdgeS004G026082P08LogDown q11EdgeS004G026082P08LogUp q11EdgeS004G026082P08LogY q11EdgeS004G026082P08LogH0 q11EdgeS004G026082P08LogP6 q11EdgeS004G026082P08LogPositive
    q11EdgeS004G026082P08LogDown_exact q11EdgeS004G026082P08LogUp_exact q11EdgeS004G026082P08LogY_exact q11EdgeS004G026082P08LogH0_exact q11EdgeS004G026082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P08LogDown = N3.frac (1386687653553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P08LogUp = N3.frac (693343826777) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P08LogY = N3.frac (287176025777) (2486199281329) := rfl
  have hBridge7 : q11EdgeS004G026082P08LogH0 = N3.frac (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508) (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465) := rfl
  have hBridge8 : q11EdgeS004G026082P08LogP6 = N3.frac (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121) (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1386687653553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1386687653552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2486199281329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2486199281328 rfl
  have hInt15 : (0 : Int) * 2486199281329 ≤ (287176025777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287176025777 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G026082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (287176025777 : Int) * (31405472513440659610415258057805463038714416693702091298909769621485998803440409431169678229089922915927995608669487707668630508 : Int) * (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) = (9018898784058699843240494925682448609657272077372110884414519412816994725421394175089017422377923414555481070791211606610831275339696604716 : Int) * 2486199281329 * 31265300325356737116410967909771443568874227763574510717555863363003932982941983091752545553566360397132408867665324902625551465 := rfl
  have hBridge21 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0) = N3.frac (9018898784058699843240494925682448609657272077372110884414519412816994725421394175089017422377923414555481070791211606610831275339696604716) (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9018898784058699843240494925682448609657272077372110884414519412816994725421394175089017422377923414555481070791211606610831275339696604716 : Int) * (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) = (18037797568117399686480989851364897219314544154744221768829038825633989450842788350178034844755846829110962141582423213221662550679393209432 : Int) * 1 * 77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) = N3.frac (18037797568117399686480989851364897219314544154744221768829038825633989450842788350178034844755846829110962141582423213221662550679393209432) (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (138665102026409088854177426355904493194696228984198266805565791719509286843528736436981541086229301432244396706988844536057489030274836880523032069081141518415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287176025777 : Int) * (314614092612490660938720639566848630206954286966885717475853687418240477796654728812593981701007764300707717424356606535471598165679981121 : Int) * (138665102026409088854177426355904493194696228984198266805565791719509286843528736436981541086229301432244396706988844536057489030274836880523032069081141518415089 : Int) = (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * 2486199281329 * 55773928931507669531705331982988952916639856221816578551487457121531487342805999750105457121015314958346799588545431435761903467427304207212281381441 := rfl
  have hBridge31 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) = N3.frac (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017) (138665102026409088854177426355904493194696228984198266805565791719509286843528736436981541086229301432244396706988844536057489030274836880523032069081141518415089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2486199281329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (287176025777 : Int) * (287176025777 : Int) * (6181186866480836088006241 : Int) = (82470069781072168453729 : Int) * 2486199281329 * 2486199281329 := rfl
  have hBridge36 : (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) = N3.frac (82470069781072168453729) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G026082P08LogY ^ 2) = (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogY) := pow_two q11EdgeS004G026082P08LogY
  have hBridge38 : (q11EdgeS004G026082P08LogY ^ 2) = N3.frac (82470069781072168453729) (6181186866480836088006241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6181186866480836088006241 - (82470069781072168453729 : Int) * 1) * (6181186866480836088006241 : Int) = (6098716796699763919552512 : Int) * 1 * 6181186866480836088006241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2)) = N3.frac (6098716796699763919552512) (6181186866480836088006241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (138665102026409088854177426355904493194696228984198266805565791719509286843528736436981541086229301432244396706988844536057489030274836880523032069081141518415089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6181186866480836088006241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (136815017101403706932944768049886692939103108226380556616364062471474363792426849121860054439737886751984907633485623727193488426072729252008570958476091009794048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6098716796699763919552512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * 6181186866480836088006241 * (136815017101403706932944768049886692939103108226380556616364062471474363792426849121860054439737886751984907633485623727193488426072729252008570958476091009794048 : Int) = (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * 138665102026409088854177426355904493194696228984198266805565791719509286843528736436981541086229301432244396706988844536057489030274836880523032069081141518415089 * (6098716796699763919552512 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))) = N3.frac (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017) (136815017101403706932944768049886692939103108226380556616364062471474363792426849121860054439737886751984907633485623727193488426072729252008570958476091009794048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (136815017101403706932944768049886692939103108226380556616364062471474363792426849121860054439737886751984907633485623727193488426072729252008570958476091009794048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * (68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 : Int) = (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * 1 * 136815017101403706932944768049886692939103108226380556616364062471474363792426849121860054439737886751984907633485623727193488426072729252008570958476091009794048 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2)))) = N3.frac (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017) (68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G026082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G026082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G026082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G026082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((693343826777 : Int) * 1099511627776 - (1386687653553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G026082P08LogUp - q11EdgeS004G026082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1386687653553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1386687653553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1386687653553 : Int) = (1 : Int) * 1099511627776 * (1386687653553 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G026082P08LogUp - q11EdgeS004G026082P08LogDown) / q11EdgeS004G026082P08LogDown) = N3.frac (1) (1386687653553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((18037797568117399686480989851364897219314544154744221768829038825633989450842788350178034844755846829110962141582423213221662550679393209432 : Int) * 68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 - (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * 77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985) * (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) = (18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229 : Int) * 77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 * 68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) = N3.frac (18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229) (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G026082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229 : Int) * 1 + (0 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) * (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) = (18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogK : Rat) * L2.lo)) = N3.frac (18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229) (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((18037797568117399686480989851364897219314544154744221768829038825633989450842788350178034844755846829110962141582423213221662550679393209432 : Int) * 68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 + (90349624769892083317909805405651248342969445158663027947258897913101128031716914565854433891203672027697179838399864886070838339678700175137169356017 : Int) * 77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985) * (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) = (18334569834128977065633783290879124443445963639436009440719383268281931780407931416886467187366547248397813728531491420405909829417273083947955489343466261429148499 : Int) * 77731767199437269694369328229087044317581983979388807470130195596510499228790837578817248222383019692260801959244117439000932957475303096985 * 68407508550701853466472384024943346469551554113190278308182031235737181896213424560930027219868943375992453816742811863596744213036364626004285479238045504897024 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) = N3.frac (18334569834128977065633783290879124443445963639436009440719383268281931780407931416886467187366547248397813728531491420405909829417273083947955489343466261429148499) (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1386687653553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18334569834128977065633783290879124443445963639436009440719383268281931780407931416886467187366547248397813728531491420405909829417273083947955489343466261429148499 : Int) * 1386687653553 + (1 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) * (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) = (18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 * 1386687653553 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogUp - q11EdgeS004G026082P08LogDown) / q11EdgeS004G026082P08LogDown)) = N3.frac (18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739) (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G026082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739 : Int) * 1 + (0 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) * (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Int) = (18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogUp - q11EdgeS004G026082P08LogDown) / q11EdgeS004G026082P08LogDown)) + ((q11EdgeS004G026082P08LogK : Rat) * L2.hi)) = N3.frac (18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739) (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (255143667512 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 ≤ (18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49242270204478292078613045304110355955779175723296836797653457414343811015667497494460175401855852987878538002317835149558047282976140929396185146718841558284632064 rfl
  have hInt114 : (18334569833920269432415332578414752792958909255763750022402871673723763726228667811133201114719423506109133246147510934979206141530449447383297691938899400216749229 : Int) * 1099511627776 < ((255143667512 : Int)+1) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29768402171582348675162558244699209216552869277437934648296788662932634074459007873414006037092776611392746156020112552896192283080860213638764581801100999871430655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogK : Rat) * L2.lo))) = N3.frac (255143667512) 1099511627776 := root129_rdn_cert (255143667512 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((255143667517 : Int)-1) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 < (18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25324010477313008073126870666737097672034521006924373450351984290430498267418959606669389228917066078027751803996689820115561365282354290150639191039677611265490943 rfl
  have hInt118 : (18334569834185955053556022195701029199514557721788020919587056162771983993647243767761481991680227103924358659477878045040394942467878700070126366873789562327718739 : Int) * 1099511627776 ≤ (255143667517 : Int) * 79010672376060640753775603548809565172332045000734771445950246077276445090126505367874181438948629599271284158337947702454239566057001143034949728519942558156062720 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53686661898747632680648732882072467500297523993810397995598261786845946822707545761204792210031563521243532354341257882338678200774646852884310537480264946890571776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogUp - q11EdgeS004G026082P08LogDown) / q11EdgeS004G026082P08LogDown)) + ((q11EdgeS004G026082P08LogK : Rat) * L2.hi))) = N3.frac (255143667517) 1099511627776 := root129_rup_cert (255143667517 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G026082P08LogPositive.lo = N3.frac (31892958439) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G026082P08LogPositive.hi = N3.frac (255143667517) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (255143667512 : Int) * 137438953472 = (31892958439 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogK : Rat) * L2.lo))) = q11EdgeS004G026082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (255143667517 : Int) * 1099511627776 = (255143667517 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P08LogY * q11EdgeS004G026082P08LogP6) / ((1 : Rat) - (q11EdgeS004G026082P08LogY ^ 2))))) + ((q11EdgeS004G026082P08LogUp - q11EdgeS004G026082P08LogDown) / q11EdgeS004G026082P08LogDown)) + ((q11EdgeS004G026082P08LogK : Rat) * L2.hi))) = q11EdgeS004G026082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G026082P08LogValue : QI := ⟨((31892958439 : Rat) / 137438953472), ((255143667517 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082P08LogValue_exact : logI q11EdgeS004G026082P08LogArgument = q11EdgeS004G026082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P08LogArgument q11EdgeS004G026082P08LogK q11EdgeS004G026082P08LogPositive q11EdgeS004G026082P08LogValue q11EdgeS004G026082P08LogK_exact q11EdgeS004G026082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P08LogArgument = N3.frac (45635153791841826512544928415150189555656961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (45635153791841826512544928415150189555656961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45635153791841826512544928415150189555656960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P08LogPositive.lo = N3.frac (31892958439) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G026082P08LogPositive.hi = N3.frac (255143667517) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082P08LogValue.lo = N3.frac (31892958439) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G026082P08LogValue.hi = N3.frac (255143667517) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31892958439 : Int) * 137438953472 = (31892958439 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G026082P08LogPositive.lo = q11EdgeS004G026082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (255143667517 : Int) * 1099511627776 = (255143667517 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082P08LogPositive.hi = q11EdgeS004G026082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P08AtanMagnitude : Rat := ((4360317664654100188031 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082P08AtanReduced : Rat := ((4360317664654100188031 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082P08AtanRatio : Rat := ((1962089385166400752124 : Rat) / 33719861358562300564093)
def q11EdgeS004G026082P08AtanDown : Rat := ((15994580099 : Rat) / 274877906944)
def q11EdgeS004G026082P08AtanUp : Rat := ((63978320397 : Rat) / 1099511627776)
def q11EdgeS004G026082P08AtanIndex : Nat := 3
theorem q11EdgeS004G026082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P08AtanArgument = q11EdgeS004G026082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P08AtanArgument = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (4360317664654100188031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4360317664654100188031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P08AtanMagnitude = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4360317664654100188031 : Int) * 5159727091150000000000 = (4360317664654100188031 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P08AtanArgument = q11EdgeS004G026082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P08AtanMagnitude = q11EdgeS004G026082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P08AtanMagnitude = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (4360317664654100188031 : Int) * 1 ≤ (1 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799409426495899811969 rfl
  have hBridge6 : q11EdgeS004G026082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P08AtanReduced = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4360317664654100188031 : Int) * 5159727091150000000000 = (4360317664654100188031 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P08AtanMagnitude = q11EdgeS004G026082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P08AtanIndex_exact : atIdx q11EdgeS004G026082P08AtanReduced = q11EdgeS004G026082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P08AtanReduced = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt12 : (1 : Int) * 5159727091150000000000 ≤ (4360317664654100188031 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29722814226082801504248 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt24 : (3 : Int) * 5159727091150000000000 ≤ (4360317664654100188031 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19403360043782801504248 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt36 : (5 : Int) * 5159727091150000000000 ≤ (4360317664654100188031 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9083905861482801504248 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G026082P08AtanIndex]
theorem q11EdgeS004G026082P08AtanRatio_exact : (q11EdgeS004G026082P08AtanReduced - (q11EdgeS004G026082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P08AtanReduced * ((q11EdgeS004G026082P08AtanIndex : Rat) / 4)) = q11EdgeS004G026082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P08AtanReduced = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G026082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4360317664654100188031 : Int) * 4 - (3 : Int) * 5159727091150000000000) * (5159727091150000000000 : Int) = (490522346291600188031 : Int) * 5159727091150000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082P08AtanReduced - ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (490522346291600188031) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20638908364600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4360317664654100188031 : Int) * (3 : Int) * (20638908364600000000000 : Int) = (13080952993962300564093 : Int) * 5159727091150000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082P08AtanReduced * ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (13080952993962300564093) (20638908364600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20638908364600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20638908364600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20638908364600000000000 + (13080952993962300564093 : Int) * 1) * (20638908364600000000000 : Int) = (33719861358562300564093 : Int) * 1 * 20638908364600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P08AtanReduced * ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33719861358562300564093) (20638908364600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20638908364600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33719861358562300564093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33719861358562300564093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (490522346291600188031 : Int) * 20638908364600000000000 * (33719861358562300564093 : Int) = (1962089385166400752124 : Int) * 5159727091150000000000 * (33719861358562300564093 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P08AtanReduced - ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P08AtanReduced * ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1962089385166400752124) (33719861358562300564093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P08AtanRatio = N3.frac (1962089385166400752124) (33719861358562300564093) := rfl
  have hInt35 : (33719861358562300564093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33719861358562300564093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1962089385166400752124 : Int) * 33719861358562300564093 = (1962089385166400752124 : Int) * 33719861358562300564093 := rfl
  have hBridge38 : ((q11EdgeS004G026082P08AtanReduced - ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P08AtanReduced * ((q11EdgeS004G026082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P08AtanDown_exact : rdn q11EdgeS004G026082P08AtanRatio = q11EdgeS004G026082P08AtanDown := by
  have hBridge1 : q11EdgeS004G026082P08AtanRatio = N3.frac (1962089385166400752124) (33719861358562300564093) := rfl
  have hInt2 : 0 < (33719861358562300564093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63978320396 : Int) * 33719861358562300564093 ≤ (1962089385166400752124 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19521616174616442255396 rfl
  have hInt4 : (1962089385166400752124 : Int) * 1099511627776 < ((63978320396 : Int)+1) * 33719861358562300564093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14198245183945858308696 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P08AtanRatio) = N3.frac (63978320396) 1099511627776 := root129_rdn_cert (63978320396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63978320396 : Int) * 274877906944 = (15994580099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P08AtanRatio) = q11EdgeS004G026082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P08AtanUp_exact : rup q11EdgeS004G026082P08AtanRatio = q11EdgeS004G026082P08AtanUp := by
  have hBridge1 : q11EdgeS004G026082P08AtanRatio = N3.frac (1962089385166400752124) (33719861358562300564093) := rfl
  have hInt2 : 0 < (33719861358562300564093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63978320397 : Int)-1) * 33719861358562300564093 < (1962089385166400752124 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19521616174616442255395 rfl
  have hInt4 : (1962089385166400752124 : Int) * 1099511627776 ≤ (63978320397 : Int) * 33719861358562300564093 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14198245183945858308697 rfl
  have hBridge5 : (rup q11EdgeS004G026082P08AtanRatio) = N3.frac (63978320397) 1099511627776 := root129_rup_cert (63978320397 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P08AtanUp = N3.frac (63978320397) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63978320397 : Int) * 1099511627776 = (63978320397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P08AtanRatio) = q11EdgeS004G026082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P08AtanH0 : Rat := ((8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G026082P08AtanH1 : Rat := ((37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G026082P08AtanH2 : Rat := ((298210833947484044946135785190280584925968418117495499540441607461057533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G026082P08AtanH3 : Rat := ((563705821755125874786773786778560621695061478895 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G026082P08AtanH4 : Rat := ((828834061652167615962287 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G026082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P08AtanP1 : Rat := ((255826592543326849801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G026082P08AtanP2 : Rat := ((65447245452329376948575482098678413739601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G026082P08AtanP3 : Rat := ((16743145795416168666004368534980488954107910032289127252669401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G026082P08AtanP4 : Rat := ((4283341937297448312303409206497129353438265560237265399764311463527875413435639201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G026082P08AtanP5 : Rat := ((1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G026082P08AtanP6 : Rat := ((280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G026082P08AtanH6_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 6 0 = q11EdgeS004G026082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P08AtanH5_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 5 1 = q11EdgeS004G026082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-255826592543326849801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH6)) = q11EdgeS004G026082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P08AtanDown ^ 2) 5 0 q11EdgeS004G026082P08AtanH6 q11EdgeS004G026082P08AtanH5 q11EdgeS004G026082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db11bfdea385bfbe : q11EdgeS004G026082P08AtanH4 = N3.frac (828834061652167615962287) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanH4_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 4 2 = q11EdgeS004G026082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH4 = N3.frac (828834061652167615962287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db11bfdea385bfbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-255826592543326849801 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-255826592543326849801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH5) = N3.frac (-255826592543326849801) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-255826592543326849801 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828834061652167615962287 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH5)) = N3.frac (828834061652167615962287) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828834061652167615962287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828834061652167615962287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH5)) = q11EdgeS004G026082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P08AtanDown ^ 2) 4 1 q11EdgeS004G026082P08AtanH5 q11EdgeS004G026082P08AtanH4 q11EdgeS004G026082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b01f4ad75507afc8 : q11EdgeS004G026082P08AtanH3 = N3.frac (563705821755125874786773786778560621695061478895) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanH3_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 3 3 = q11EdgeS004G026082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH3 = N3.frac (563705821755125874786773786778560621695061478895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b01f4ad75507afc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P08AtanH4 = N3.frac (828834061652167615962287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db11bfdea385bfbe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-255826592543326849801 : Int) * (828834061652167615962287 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-212037793776319730329636731919921758929454887 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH4) = N3.frac (-212037793776319730329636731919921758929454887) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-212037793776319730329636731919921758929454887 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563705821755125874786773786778560621695061478895 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH4)) = N3.frac (563705821755125874786773786778560621695061478895) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563705821755125874786773786778560621695061478895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563705821755125874786773786778560621695061478895 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH4)) = q11EdgeS004G026082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P08AtanDown ^ 2) 3 2 q11EdgeS004G026082P08AtanH4 q11EdgeS004G026082P08AtanH3 q11EdgeS004G026082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0fdfcd39c53f7c1e : q11EdgeS004G026082P08AtanH2 = N3.frac (298210833947484044946135785190280584925968418117495499540441607461057533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanH2_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 2 4 = q11EdgeS004G026082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH2 = N3.frac (298210833947484044946135785190280584925968418117495499540441607461057533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0fdfcd39c53f7c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P08AtanH3 = N3.frac (563705821755125874786773786778560621695061478895) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b01f4ad75507afc8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-255826592543326849801 : Int) * (563705821755125874786773786778560621695061478895 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-144210939576449819426415618918615996664047847926873626007044596449895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH3) = N3.frac (-144210939576449819426415618918615996664047847926873626007044596449895) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-144210939576449819426415618918615996664047847926873626007044596449895 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298210833947484044946135785190280584925968418117495499540441607461057533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH3)) = N3.frac (298210833947484044946135785190280584925968418117495499540441607461057533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298210833947484044946135785190280584925968418117495499540441607461057533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298210833947484044946135785190280584925968418117495499540441607461057533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH3)) = q11EdgeS004G026082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P08AtanDown ^ 2) 2 3 q11EdgeS004G026082P08AtanH3 q11EdgeS004G026082P08AtanH2 q11EdgeS004G026082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e76122e899ea3ef : q11EdgeS004G026082P08AtanH1 = N3.frac (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanH1_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 1 5 = q11EdgeS004G026082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH1 = N3.frac (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3e76122e899ea3ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P08AtanH2 = N3.frac (298210833947484044946135785190280584925968418117495499540441607461057533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0fdfcd39c53f7c1e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-255826592543326849801 : Int) * (298210833947484044946135785190280584925968418117495499540441607461057533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-76290261508288703178160357104766604460807852277747996637762787060867103165522543188910600933 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH2) = N3.frac (-76290261508288703178160357104766604460807852277747996637762787060867103165522543188910600933) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-76290261508288703178160357104766604460807852277747996637762787060867103165522543188910600933 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH2)) = N3.frac (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH2)) = q11EdgeS004G026082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P08AtanDown ^ 2) 1 4 q11EdgeS004G026082P08AtanH2 q11EdgeS004G026082P08AtanH1 q11EdgeS004G026082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e1e417b17c4946c : q11EdgeS004G026082P08AtanH0 = N3.frac (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanH0_exact : hsum (-q11EdgeS004G026082P08AtanDown ^ 2) 0 6 = q11EdgeS004G026082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge8 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (-255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P08AtanH0 = N3.frac (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2e1e417b17c4946c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P08AtanH1 = N3.frac (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3e76122e899ea3ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-255826592543326849801 : Int) * (37568134581153014171062715964700541811770328062668753915118112717008099316460939787080272907547 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9610927858105499260788557419432748709762684613901567188205445427519252015896179322261215646945948448192878428348147 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH1) = N3.frac (-9610927858105499260788557419432748709762684613901567188205445427519252015896179322261215646945948448192878428348147) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9610927858105499260788557419432748709762684613901567188205445427519252015896179322261215646945948448192878428348147 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH1)) = N3.frac (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P08AtanDown ^ 2)) * q11EdgeS004G026082P08AtanH1)) = q11EdgeS004G026082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P08AtanDown ^ 2) 0 5 q11EdgeS004G026082P08AtanH1 q11EdgeS004G026082P08AtanH0 q11EdgeS004G026082P08AtanH1_exact hBridge33
theorem q11EdgeS004G026082P08AtanP0_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32a5c886ee7146e4 : q11EdgeS004G026082P08AtanP1 = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanP1_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP1 = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_32a5c886ee7146e4
  have hBridge2 : q11EdgeS004G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge10 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (255826592543326849801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08AtanP0 * (q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255826592543326849801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (255826592543326849801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P08AtanP0 * (q11EdgeS004G026082P08AtanDown ^ 2)) = q11EdgeS004G026082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08AtanDown ^ 2) 0 q11EdgeS004G026082P08AtanP0 q11EdgeS004G026082P08AtanP1 q11EdgeS004G026082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9025281f6241b68c : q11EdgeS004G026082P08AtanP2 = N3.frac (65447245452329376948575482098678413739601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanP2_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP2 = N3.frac (65447245452329376948575482098678413739601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9025281f6241b68c
  have hBridge2 : q11EdgeS004G026082P08AtanP1 = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_32a5c886ee7146e4
  have hBridge3 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge10 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255826592543326849801 : Int) * (255826592543326849801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (65447245452329376948575482098678413739601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08AtanP1 * (q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (65447245452329376948575482098678413739601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65447245452329376948575482098678413739601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (65447245452329376948575482098678413739601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P08AtanP1 * (q11EdgeS004G026082P08AtanDown ^ 2)) = q11EdgeS004G026082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08AtanDown ^ 2) 1 q11EdgeS004G026082P08AtanP1 q11EdgeS004G026082P08AtanP2 q11EdgeS004G026082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07426ad6abd6392c : q11EdgeS004G026082P08AtanP3 = N3.frac (16743145795416168666004368534980488954107910032289127252669401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanP3_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP3 = N3.frac (16743145795416168666004368534980488954107910032289127252669401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07426ad6abd6392c
  have hBridge2 : q11EdgeS004G026082P08AtanP2 = N3.frac (65447245452329376948575482098678413739601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9025281f6241b68c
  have hBridge3 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge10 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65447245452329376948575482098678413739601 : Int) * (255826592543326849801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (16743145795416168666004368534980488954107910032289127252669401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08AtanP2 * (q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (16743145795416168666004368534980488954107910032289127252669401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16743145795416168666004368534980488954107910032289127252669401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (16743145795416168666004368534980488954107910032289127252669401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P08AtanP2 * (q11EdgeS004G026082P08AtanDown ^ 2)) = q11EdgeS004G026082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08AtanDown ^ 2) 2 q11EdgeS004G026082P08AtanP2 q11EdgeS004G026082P08AtanP3 q11EdgeS004G026082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f94da4c2edddc331 : q11EdgeS004G026082P08AtanP4 = N3.frac (4283341937297448312303409206497129353438265560237265399764311463527875413435639201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanP4_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP4 = N3.frac (4283341937297448312303409206497129353438265560237265399764311463527875413435639201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f94da4c2edddc331
  have hBridge2 : q11EdgeS004G026082P08AtanP3 = N3.frac (16743145795416168666004368534980488954107910032289127252669401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07426ad6abd6392c
  have hBridge3 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge10 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16743145795416168666004368534980488954107910032289127252669401 : Int) * (255826592543326849801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4283341937297448312303409206497129353438265560237265399764311463527875413435639201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08AtanP3 * (q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (4283341937297448312303409206497129353438265560237265399764311463527875413435639201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4283341937297448312303409206497129353438265560237265399764311463527875413435639201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4283341937297448312303409206497129353438265560237265399764311463527875413435639201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P08AtanP3 * (q11EdgeS004G026082P08AtanDown ^ 2)) = q11EdgeS004G026082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08AtanDown ^ 2) 3 q11EdgeS004G026082P08AtanP3 q11EdgeS004G026082P08AtanP4 q11EdgeS004G026082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_28780c43d184c858 : q11EdgeS004G026082P08AtanP5 = N3.frac (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanP5_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP5 = N3.frac (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_28780c43d184c858
  have hBridge2 : q11EdgeS004G026082P08AtanP4 = N3.frac (4283341937297448312303409206497129353438265560237265399764311463527875413435639201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f94da4c2edddc331
  have hBridge3 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge10 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4283341937297448312303409206497129353438265560237265399764311463527875413435639201 : Int) * (255826592543326849801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08AtanP4 * (q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P08AtanP4 * (q11EdgeS004G026082P08AtanDown ^ 2)) = q11EdgeS004G026082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08AtanDown ^ 2) 4 q11EdgeS004G026082P08AtanP4 q11EdgeS004G026082P08AtanP5 q11EdgeS004G026082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aca4797d39840a04 : q11EdgeS004G026082P08AtanP6 = N3.frac (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanP6_exact : (q11EdgeS004G026082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P08AtanP6 = N3.frac (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aca4797d39840a04
  have hBridge2 : q11EdgeS004G026082P08AtanP5 = N3.frac (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_28780c43d184c858
  have hBridge3 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15994580099 : Int) * (15994580099 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (255826592543326849801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P08AtanDown ^ 2) = (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanDown) := pow_two q11EdgeS004G026082P08AtanDown
  have hBridge10 : (q11EdgeS004G026082P08AtanDown ^ 2) = N3.frac (255826592543326849801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1095792772516738573445067906319020214551981354219691073594205220721586939364223042465819309542154649001 : Int) * (255826592543326849801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P08AtanP5 * (q11EdgeS004G026082P08AtanDown ^ 2)) = N3.frac (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P08AtanP5 * (q11EdgeS004G026082P08AtanDown ^ 2)) = q11EdgeS004G026082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P08AtanDown ^ 2) 5 q11EdgeS004G026082P08AtanP5 q11EdgeS004G026082P08AtanP6 q11EdgeS004G026082P08AtanP5_exact hBridge19
def q11EdgeS004G026082P08AtanSeries : QI := ⟨((133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141 : Rat) / (45045 * 2 ^ 494)), ((133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G026082P08AtanShifted : QI := ⟨((154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G026082P08AtanPositive : QI := ⟨((154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G026082P08AtanValue : QI := ⟨((385721605809 : Rat) / 549755813888), ((192860802905 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_671a10199d97d876 : q11EdgeS004G026082P08AtanSeries.lo = N3.frac (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_022d629624ac78c8 : q11EdgeS004G026082P08AtanSeries.hi = N3.frac (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanSeries_exact : atser q11EdgeS004G026082P08AtanRatio = q11EdgeS004G026082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P08AtanRatio q11EdgeS004G026082P08AtanDown q11EdgeS004G026082P08AtanUp q11EdgeS004G026082P08AtanH0 q11EdgeS004G026082P08AtanP6 q11EdgeS004G026082P08AtanSeries
    q11EdgeS004G026082P08AtanDown_exact q11EdgeS004G026082P08AtanUp_exact q11EdgeS004G026082P08AtanH0_exact q11EdgeS004G026082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P08AtanDown = N3.frac (15994580099) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G026082P08AtanUp = N3.frac (63978320397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082P08AtanH0 = N3.frac (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2e1e417b17c4946c
  have hBridge7 : q11EdgeS004G026082P08AtanP6 = N3.frac (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aca4797d39840a04
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15994580099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15994580099 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15994580099 : Int) * (8523386039048573905148391064267918615952818351146271726839346844929444869123968493712140820176568595013992495722471693 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (136327980716260757077617169358409081098870572322206151600150981216066937962807886033431214197081681715919194998617988367948637607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanH0) = N3.frac (136327980716260757077617169358409081098870572322206151600150981216066937962807886033431214197081681715919194998617988367948637607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15994580099 : Int) * (280332931126562127325616801334741623728782031598935554401501382065150544712227547524210337874851956862897819647680201698801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) = N3.frac (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) / (13 : Rat)) = N3.frac (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((136327980716260757077617169358409081098870572322206151600150981216066937962807886033431214197081681715919194998617988367948637607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanH0) - ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) / (13 : Rat))) = N3.frac (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((136327980716260757077617169358409081098870572322206151600150981216066937962807886033431214197081681715919194998617988367948637607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4483807521291248252009414583528695012199323256121123768013785861300252423893204413590311390863173061810511937607276945607948466761299 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (133908462856847994060141293291407049575848400653098583090943208373492053630533180472529099545885755719002244631853730782691120373583987882542885357519211 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanH0) + ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) / (13 : Rat))) = N3.frac (133908462856847994060141293291407049575848400653098583090943208373492053630533180472529099545885755719002244631853730782691120373583987882542885357519211) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63978320397 : Int) * 274877906944 - (15994580099 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G026082P08AtanUp - q11EdgeS004G026082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((133908462856847994060141293291407049575848400653098583090943208373492053630533180472529099545885755719002244631853730782691120373583987882542885357519211 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanH0) + ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P08AtanUp - q11EdgeS004G026082P08AtanDown)) = N3.frac (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082P08AtanSeries.lo = N3.frac (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_671a10199d97d876
  have hBridge52 : q11EdgeS004G026082P08AtanSeries.hi = N3.frac (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_022d629624ac78c8
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanH0) - ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) / (13 : Rat))) = q11EdgeS004G026082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanH0) + ((q11EdgeS004G026082P08AtanDown * q11EdgeS004G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P08AtanUp - q11EdgeS004G026082P08AtanDown)) = q11EdgeS004G026082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a56564c7e8f5be2 : q11EdgeS004G026082P08AtanShifted.lo = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_086d77da9e3b9ff2 : q11EdgeS004G026082P08AtanShifted.hi = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanShifted_exact : atanS q11EdgeS004G026082P08AtanReduced = q11EdgeS004G026082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P08AtanReduced q11EdgeS004G026082P08AtanRatio q11EdgeS004G026082P08AtanIndex q11EdgeS004G026082P08AtanSeries q11EdgeS004G026082P08AtanShifted
    q11EdgeS004G026082P08AtanIndex_exact q11EdgeS004G026082P08AtanRatio_exact q11EdgeS004G026082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P08AtanSeries.lo = N3.frac (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_671a10199d97d876
  have hBridge9 : q11EdgeS004G026082P08AtanSeries.hi = N3.frac (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_022d629624ac78c8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (133908462856847962987355170743056663150605336799242148549633043454104341294997161661779801965979169538144305950064412435843392755154754819460010701717141 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G026082P08AtanSeries.lo) = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (133908462858943382881638612484033884195132571165096008696841463863116356095947061863445452151084365375283939339737541840979393012625016114885985977008491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G026082P08AtanSeries.hi) = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P08AtanShifted.lo = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a56564c7e8f5be2
  have hBridge21 : q11EdgeS004G026082P08AtanShifted.hi = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_086d77da9e3b9ff2
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G026082P08AtanSeries.lo) = q11EdgeS004G026082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G026082P08AtanSeries.hi) = q11EdgeS004G026082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f1b8c1f2a5222903 : q11EdgeS004G026082P08AtanPositive.lo = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce89ebc6fba5ca2d : q11EdgeS004G026082P08AtanPositive.hi = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P08AtanPositive_exact : atanP q11EdgeS004G026082P08AtanMagnitude = q11EdgeS004G026082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P08AtanMagnitude q11EdgeS004G026082P08AtanReduced q11EdgeS004G026082P08AtanShifted q11EdgeS004G026082P08AtanPositive
    q11EdgeS004G026082P08AtanReduced_exact q11EdgeS004G026082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P08AtanMagnitude = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hInt5 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (4360317664654100188031 : Int) * 1 ≤ (1 : Int) * 5159727091150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799409426495899811969 rfl
  have hBridge8 : q11EdgeS004G026082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P08AtanShifted.lo = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a56564c7e8f5be2
  have hBridge10 : q11EdgeS004G026082P08AtanShifted.hi = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_086d77da9e3b9ff2
  have hBridge11 : q11EdgeS004G026082P08AtanPositive.lo = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1b8c1f2a5222903
  have hBridge12 : q11EdgeS004G026082P08AtanPositive.hi = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce89ebc6fba5ca2d
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G026082P08AtanShifted.lo = q11EdgeS004G026082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G026082P08AtanShifted.hi = q11EdgeS004G026082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G026082P08AtanValue_exact : atanI q11EdgeS004G026082P08AtanArgument = q11EdgeS004G026082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P08AtanArgument q11EdgeS004G026082P08AtanMagnitude q11EdgeS004G026082P08AtanPositive q11EdgeS004G026082P08AtanValue
    q11EdgeS004G026082P08AtanMagnitude_exact q11EdgeS004G026082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P08AtanArgument = N3.frac (4360317664654100188031) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (4360317664654100188031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4360317664654100188031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P08AtanPositive.lo = N3.frac (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1b8c1f2a5222903
  have hBridge10 : q11EdgeS004G026082P08AtanPositive.hi = N3.frac (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce89ebc6fba5ca2d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (771443211618 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192231760972279616212632500977575453074996459070707585844274979529125301713463328361760793062729495546482855904187130854589334759655963095659446028687047090407898873856 rfl
  have hInt13 : (154158924297922258612602631437149043084581452857293896902604573610549476586447894916074039001958222825426899088364501165501249319593365973940886930935085773246725736581 : Int) * 1099511627776 < ((771443211618 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27485681916757680760155072797476384803824796142329328984554278668257307622687206573112938831793935454914650521381246220919187216083944422499680499312952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P08AtanPositive.lo) = N3.frac (771443211618) 1099511627776 := root129_rdn_cert (771443211618 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((771443211620 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192235019431639623220243695141267327854805865154515548250897708403650077856467618570438813608675057770445749350726408397598589259457738064396234557981888578199522115583 rfl
  have hInt17 : (154158924298122093426348830674488575247403471613725605019781072898543352925500614498069186407084587501934690128081550517860373901354461894601788907967144917520255956859 : Int) * 1099511627776 ≤ (771443211620 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27482423457397673752543878633784510024015390058521366577931549793732531479682916364434918285848373230951757074841968677909932716282169453762891970018111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS004G026082P08AtanPositive.hi) = N3.frac (771443211620) 1099511627776 := root129_rup_cert (771443211620 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P08AtanValue.lo = N3.frac (385721605809) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G026082P08AtanValue.hi = N3.frac (192860802905) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771443211618 : Int) * 549755813888 = (385721605809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P08AtanPositive.lo) = q11EdgeS004G026082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (771443211620 : Int) * 274877906944 = (192860802905 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P08AtanPositive.hi) = q11EdgeS004G026082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P08 : EV := ⟨⟨((-10703040671 : Rat) / 274877906944), ((-42812162679 : Rat) / 1099511627776)⟩, ⟨((31892958439 : Rat) / 274877906944), ((255143667517 : Rat) / 2199023255552)⟩, ⟨((385721605809 : Rat) / 549755813888), ((192860802905 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G026082P08AtU_exact : edge q11EdgeS004G026082P08U q11EdgeS004G026082Y = q11EdgeS004G026082P08 := by
  refine q11Edge082_exact q11EdgeS004G026082P08U q11EdgeS004G026082Y q11EdgeS004G026082P08LogArgument q11EdgeS004G026082P08AtanArgument q11EdgeS004G026082P08LogValue q11EdgeS004G026082P08AtanValue q11EdgeS004G026082P08
    q11EdgeS004G026082P08LogArgument_exact q11EdgeS004G026082P08AtanArgument_exact q11EdgeS004G026082P08LogValue_exact q11EdgeS004G026082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P08U = N3.frac (4360317664654100188031) (6015342333485144845000) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (6015342333485144845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6015342333485144844999 rfl
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (4360317664654100188031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4360317664654100188031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P08LogValue.lo = N3.frac (31892958439) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G026082P08LogValue.hi = N3.frac (255143667517) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (31892958439 : Int) * (274877906944 : Int) = (31892958439 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) = N3.frac (31892958439) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (255143667517 : Int) * (2199023255552 : Int) = (255143667517 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) = N3.frac (255143667517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P08AtanValue.lo = N3.frac (385721605809) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G026082P08AtanValue.hi = N3.frac (192860802905) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((31892958439 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-242984948505 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) - (1 : Rat)) = N3.frac (-242984948505) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (330696942036006691982054260736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4360317664654100188031 : Int) * (-242984948505 : Int) * (330696942036006691982054260736000 : Int) = (-211898312642283678565164670468731 : Int) * 6015342333485144845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) - (1 : Rat))) = N3.frac (-211898312642283678565164670468731) (330696942036006691982054260736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (385721605809 : Int) * (5167139719312604562219597824 : Int) = (3109715967397778925766171875 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.lo) = N3.frac (3109715967397778925766171875) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (330696942036006691982054260736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (330696942036006691982054260736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-211898312642283678565164670468731 : Int) * 5167139719312604562219597824 + (3109715967397778925766171875 : Int) * 330696942036006691982054260736000) * (330696942036006691982054260736000 : Int) = (-12876490728825827316129670468731 : Int) * 330696942036006691982054260736000 * 5167139719312604562219597824 := rfl
  have hBridge57 : ((q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.lo)) = N3.frac (-12876490728825827316129670468731) (330696942036006691982054260736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((255143667517 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1943879588035 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1943879588035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2645575536288053535856434085888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4360317664654100188031 : Int) * (-1943879588035 : Int) * (2645575536288053535856434085888000 : Int) = (-1695186501133909110856663263561817 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1695186501133909110856663263561817) (2645575536288053535856434085888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2583569859656302281109798912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (192860802905 : Int) * (2583569859656302281109798912 : Int) = (1554857983702920499673046875 : Int) * 1203068466697028969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.hi) = N3.frac (1554857983702920499673046875) (2583569859656302281109798912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2645575536288053535856434085888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2583569859656302281109798912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2645575536288053535856434085888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1695186501133909110856663263561817 : Int) * 2583569859656302281109798912 + (1554857983702920499673046875 : Int) * 2645575536288053535856434085888000) * (2645575536288053535856434085888000 : Int) = (-103011925822118519191463263561817 : Int) * 2645575536288053535856434085888000 * 2583569859656302281109798912 := rfl
  have hBridge77 : ((q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.hi)) = N3.frac (-103011925822118519191463263561817) (2645575536288053535856434085888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (330696942036006691982054260736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-42812162684 : Int) * 330696942036006691982054260736000 ≤ (-12876490728825827316129670468731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252978685300766101780086856351744 rfl
  have hInt80 : (-12876490728825827316129670468731 : Int) * 1099511627776 < ((-42812162684 : Int)+1) * 330696942036006691982054260736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77718256735240590201967404384255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.lo))) = N3.frac (-42812162684) 1099511627776 := root129_rdn_cert (-42812162684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2645575536288053535856434085888000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-42812162679 : Int)-1) * 2645575536288053535856434085888000 < (-103011925822118519191463263561817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774291256634400887575430989611007 rfl
  have hInt84 : (-103011925822118519191463263561817 : Int) * 1099511627776 ≤ (-42812162679 : Int) * 2645575536288053535856434085888000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1871284279653652648281003096276992 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.hi))) = N3.frac (-42812162679) 1099511627776 := root129_rup_cert (-42812162679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P08.g.lo = N3.frac (-10703040671) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-42812162684 : Int) * 274877906944 = (-10703040671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.lo))) = q11EdgeS004G026082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P08.g.hi = N3.frac (-42812162679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-42812162679 : Int) * 1099511627776 = (-42812162679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P08AtanValue.hi))) = q11EdgeS004G026082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P08.l.lo = N3.frac (31892958439) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (31892958439 : Int) * 274877906944 = (31892958439 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.lo) = q11EdgeS004G026082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P08.l.hi = N3.frac (255143667517) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (255143667517 : Int) * 2199023255552 = (255143667517 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P08LogValue.hi) = q11EdgeS004G026082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P08.a.lo = N3.frac (385721605809) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (385721605809 : Int) * 549755813888 = (385721605809 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G026082P08AtanValue.lo = q11EdgeS004G026082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P08.a.hi = N3.frac (192860802905) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192860802905 : Int) * 274877906944 = (192860802905 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G026082P08AtanValue.hi = q11EdgeS004G026082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P08_exact : edge (q11EdgeS004G026082X - pinnedEdge 8) q11EdgeS004G026082Y = q11EdgeS004G026082P08 := by
  rw [q11EdgeS004G026082P08U_exact]
  exact q11EdgeS004G026082P08AtU_exact

end Li2Lean.P0.Q11Data
end
