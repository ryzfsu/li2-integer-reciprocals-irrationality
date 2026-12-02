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
def q11EdgeS004G026082P04U : Rat := ((7367988831396672610531 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082P04LogArgument : Rat := ((80910043074733345697391891118467478412101961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082P04AtanArgument : Rat := ((7367988831396672610531 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082P04U_exact : q11EdgeS004G026082X - pinnedEdge 4 = q11EdgeS004G026082P04U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (24 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (7367988831396672610531 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 4) = N3.frac (7367988831396672610531) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P04U = N3.frac (7367988831396672610531) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7367988831396672610531 : Int) * 6015342333485144845000 = (7367988831396672610531 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 4) = q11EdgeS004G026082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P04LogArgument_exact : q11EdgeS004G026082P04U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P04LogArgument := by
  have hBridge1 : q11EdgeS004G026082P04U = N3.frac (7367988831396672610531) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7367988831396672610531 : Int) * (7367988831396672610531 : Int) * (36184343389018507536765812290630074025000000 : Int) = (54287259419586105289069391118467478412101961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082P04U * q11EdgeS004G026082P04U) = N3.frac (54287259419586105289069391118467478412101961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04U ^ 2) = (q11EdgeS004G026082P04U * q11EdgeS004G026082P04U) := pow_two q11EdgeS004G026082P04U
  have hBridge8 : (q11EdgeS004G026082P04U ^ 2) = N3.frac (54287259419586105289069391118467478412101961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54287259419586105289069391118467478412101961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (80910043074733345697391891118467478412101961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P04U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (80910043074733345697391891118467478412101961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P04LogArgument = N3.frac (80910043074733345697391891118467478412101961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80910043074733345697391891118467478412101961 : Int) * 36184343389018507536765812290630074025000000 = (80910043074733345697391891118467478412101961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P04U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P04AtanArgument_exact : q11EdgeS004G026082P04U / q11EdgeS004G026082Y = q11EdgeS004G026082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P04U = N3.frac (7367988831396672610531) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7367988831396672610531 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (7367988831396672610531 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P04U / q11EdgeS004G026082Y) = N3.frac (7367988831396672610531) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P04AtanArgument = N3.frac (7367988831396672610531) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7367988831396672610531 : Int) * 5159727091150000000000 = (7367988831396672610531 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P04U / q11EdgeS004G026082Y) = q11EdgeS004G026082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P04LogK : Int := 1
def q11EdgeS004G026082P04LogDown : Rat := ((1229282126361 : Rat) / 1099511627776)
def q11EdgeS004G026082P04LogUp : Rat := ((614641063181 : Rat) / 549755813888)
def q11EdgeS004G026082P04LogY : Rat := ((129770498585 : Rat) / 2328793754137)
theorem q11EdgeS004G026082P04LogK_exact : logRed q11EdgeS004G026082P04LogArgument = q11EdgeS004G026082P04LogK := by
  have hBridge1 : q11EdgeS004G026082P04LogArgument = N3.frac (80910043074733345697391891118467478412101961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4521537762728726686271449273975049831836359 : Int) * 80910043074733345697391891118467478412101961 + (10110389767565656235181833345723328608841271 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P04LogArgument.num = (80910043074733345697391891118467478412101961 : Int) ∧ q11EdgeS004G026082P04LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (-4521537762728726686271449273975049831836359) (10110389767565656235181833345723328608841271) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 80910043074733345697391891118467478412101961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (80910043074733345697391891118467478412101961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 80910043074733345697391891118467478412101961 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (80910043074733345697391891118467478412101961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (80910043074733345697391891118467478412101961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P04LogArgument / pow2z (1 : Int)) = N3.frac (80910043074733345697391891118467478412101961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (80910043074733345697391891118467478412101961 : Int) * 3 ≤ (4 : Int) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46744617887948023201950824969638156963694117 rfl
  have hBridge42 : (q11EdgeS004G026082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (72368686778037015073531624581260148050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72368686778037015073531624581260148049999999 rfl
  have hInt45 : (2 : Int) * 72368686778037015073531624581260148050000000 ≤ (80910043074733345697391891118467478412101961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97992755668126006945112424192882139136305883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 80910043074733345697391891118467478412101961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G026082P04LogDown_exact : rdn (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK) = q11EdgeS004G026082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogArgument = N3.frac (80910043074733345697391891118467478412101961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72368686778037015073531624581260148050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80910043074733345697391891118467478412101961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (80910043074733345697391891118467478412101961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK) = N3.frac (80910043074733345697391891118467478412101961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (72368686778037015073531624581260148050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1229282126361 : Int) * 72368686778037015073531624581260148050000000 ≤ (80910043074733345697391891118467478412101961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67809021729519886418883415594699130741668736 rfl
  have hInt18 : (80910043074733345697391891118467478412101961 : Int) * 1099511627776 < ((1229282126361 : Int)+1) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4559665048517128654648208986561017308331263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK)) = N3.frac (1229282126361) 1099511627776 := root129_rdn_cert (1229282126361 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P04LogDown = N3.frac (1229282126361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1229282126361 : Int) * 1099511627776 = (1229282126361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK)) = q11EdgeS004G026082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P04LogUp_exact : rup (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK) = q11EdgeS004G026082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogArgument = N3.frac (80910043074733345697391891118467478412101961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72368686778037015073531624581260148050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80910043074733345697391891118467478412101961 : Int) * 1 * (72368686778037015073531624581260148050000000 : Int) = (80910043074733345697391891118467478412101961 : Int) * 36184343389018507536765812290630074025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK) = N3.frac (80910043074733345697391891118467478412101961) (72368686778037015073531624581260148050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (72368686778037015073531624581260148050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1229282126362 : Int)-1) * 72368686778037015073531624581260148050000000 < (80910043074733345697391891118467478412101961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67809021729519886418883415594699130741668735 rfl
  have hInt18 : (80910043074733345697391891118467478412101961 : Int) * 1099511627776 ≤ (1229282126362 : Int) * 72368686778037015073531624581260148050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4559665048517128654648208986561017308331264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK)) = N3.frac (1229282126362) 1099511627776 := root129_rup_cert (1229282126362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P04LogUp = N3.frac (614641063181) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1229282126362 : Int) * 549755813888 = (614641063181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P04LogArgument / pow2z q11EdgeS004G026082P04LogK)) = q11EdgeS004G026082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P04LogY_exact : logCoordinate q11EdgeS004G026082P04LogDown = q11EdgeS004G026082P04LogY := by
  have hBridge1 : q11EdgeS004G026082P04LogDown = N3.frac (1229282126361) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1229282126361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (129770498585 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P04LogDown - (1 : Rat)) = N3.frac (129770498585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1229282126361 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2328793754137 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P04LogDown + (1 : Rat)) = N3.frac (2328793754137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129770498585 : Int) * 1099511627776 * (2328793754137 : Int) = (129770498585 : Int) * 1099511627776 * (2328793754137 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P04LogDown - (1 : Rat)) / (q11EdgeS004G026082P04LogDown + (1 : Rat))) = N3.frac (129770498585) (2328793754137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P04LogDown = ((q11EdgeS004G026082P04LogDown - (1 : Rat)) / (q11EdgeS004G026082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P04LogDown = N3.frac (129770498585) (2328793754137) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt23 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129770498585 : Int) * 2328793754137 = (129770498585 : Int) * 2328793754137 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P04LogDown = q11EdgeS004G026082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P04LogH0 : Rat := ((464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476 : Rat) / 464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051)
def q11EdgeS004G026082P04LogH1 : Rat := ((28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713 : Rat) / 85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779)
def q11EdgeS004G026082P04LogH2 : Rat := ((15826536614705742951644735943987539495775777798008969024592373093284479936416 : Rat) / 78957131994345632492951049084856086426641927746218444242682797994373630711455)
def q11EdgeS004G026082P04LogH3 : Rat := ((2918835290485538785000716523395987668706968317601039 : Rat) / 20382495034799136364521390605173468346852860395889173)
def q11EdgeS004G026082P04LogH4 : Rat := ((59807647283109517433782484 : Rat) / 536904754581442698456862131)
def q11EdgeS004G026082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P04LogP1 : Rat := ((16840382302999487002225 : Rat) / 5423280349307502004614769)
def q11EdgeS004G026082P04LogP2 : Rat := ((283598476111178305651696823511516717154950625 : Rat) / 29411969747184900958905325548590863415372092923361)
def q11EdgeS004G026082P04LogP3 : Rat := ((4775906758260309913587121643461232849869451038326013580999140140625 : Rat) / 159509357564334611096870806232032497831599854032764533823601612109845718609)
def q11EdgeS004G026082P04LogP4 : Rat := ((80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625 : Rat) / 865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321)
def q11EdgeS004G026082P04LogP5 : Rat := ((1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625 : Rat) / 4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849)
def q11EdgeS004G026082P04LogP6 : Rat := ((22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625 : Rat) / 25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881)
theorem q11EdgeS004G026082P04LogH6_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 6 0 = q11EdgeS004G026082P04LogH6 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P04LogH5_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 5 1 = q11EdgeS004G026082P04LogH5 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16840382302999487002225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5423280349307502004614769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH6)) = q11EdgeS004G026082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 5 0 q11EdgeS004G026082P04LogH6 q11EdgeS004G026082P04LogH5 q11EdgeS004G026082P04LogH6_exact hBridge32
theorem q11EdgeS004G026082P04LogH4_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 4 2 = q11EdgeS004G026082P04LogH4 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH4 = N3.frac (59807647283109517433782484) (536904754581442698456862131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59656083842382522050762459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16840382302999487002225 : Int) * (1 : Int) * (59656083842382522050762459 : Int) = (16840382302999487002225 : Int) * 5423280349307502004614769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH5) = N3.frac (16840382302999487002225) (59656083842382522050762459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59656083842382522050762459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (536904754581442698456862131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59656083842382522050762459 + (16840382302999487002225 : Int) * 9) * (536904754581442698456862131 : Int) = (59807647283109517433782484 : Int) * 9 * 59656083842382522050762459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH5)) = N3.frac (59807647283109517433782484) (536904754581442698456862131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (536904754581442698456862131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (536904754581442698456862131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59807647283109517433782484 : Int) * 536904754581442698456862131 = (59807647283109517433782484 : Int) * 536904754581442698456862131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH5)) = q11EdgeS004G026082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 4 1 q11EdgeS004G026082P04LogH5 q11EdgeS004G026082P04LogH4 q11EdgeS004G026082P04LogH5_exact hBridge32
theorem q11EdgeS004G026082P04LogH3_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 3 3 = q11EdgeS004G026082P04LogH3 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH3 = N3.frac (2918835290485538785000716523395987668706968317601039) (20382495034799136364521390605173468346852860395889173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P04LogH4 = N3.frac (59807647283109517433782484) (536904754581442698456862131) := rfl
  have hInt19 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (536904754581442698456862131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2911785004971305194931627229310495478121837199412739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16840382302999487002225 : Int) * (59807647283109517433782484 : Int) * (2911785004971305194931627229310495478121837199412739 : Int) = (1007183644890512867012756297927455797875874026900 : Int) * 5423280349307502004614769 * 536904754581442698456862131 := rfl
  have hBridge23 : ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH4) = N3.frac (1007183644890512867012756297927455797875874026900) (2911785004971305194931627229310495478121837199412739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2911785004971305194931627229310495478121837199412739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20382495034799136364521390605173468346852860395889173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2911785004971305194931627229310495478121837199412739 + (1007183644890512867012756297927455797875874026900 : Int) * 7) * (20382495034799136364521390605173468346852860395889173 : Int) = (2918835290485538785000716523395987668706968317601039 : Int) * 7 * 2911785004971305194931627229310495478121837199412739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH4)) = N3.frac (2918835290485538785000716523395987668706968317601039) (20382495034799136364521390605173468346852860395889173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20382495034799136364521390605173468346852860395889173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20382495034799136364521390605173468346852860395889173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2918835290485538785000716523395987668706968317601039 : Int) * 20382495034799136364521390605173468346852860395889173 = (2918835290485538785000716523395987668706968317601039 : Int) * 20382495034799136364521390605173468346852860395889173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH4)) = q11EdgeS004G026082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 3 2 q11EdgeS004G026082P04LogH4 q11EdgeS004G026082P04LogH3 q11EdgeS004G026082P04LogH4_exact hBridge32
theorem q11EdgeS004G026082P04LogH2_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 2 4 = q11EdgeS004G026082P04LogH2 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH2 = N3.frac (15826536614705742951644735943987539495775777798008969024592373093284479936416) (78957131994345632492951049084856086426641927746218444242682797994373630711455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P04LogH3 = N3.frac (2918835290485538785000716523395987668706968317601039) (20382495034799136364521390605173468346852860395889173) := rfl
  have hInt19 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20382495034799136364521390605173468346852860395889173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15791426398869126498590209816971217285328385549243688848536559598874726142291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16840382302999487002225 : Int) * (2918835290485538785000716523395987668706968317601039 : Int) * (15791426398869126498590209816971217285328385549243688848536559598874726142291 : Int) = (7022043167323290610905225403264442089478449753056035211162698881950758825 : Int) * 5423280349307502004614769 * 20382495034799136364521390605173468346852860395889173 := rfl
  have hBridge23 : ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH3) = N3.frac (7022043167323290610905225403264442089478449753056035211162698881950758825) (15791426398869126498590209816971217285328385549243688848536559598874726142291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15791426398869126498590209816971217285328385549243688848536559598874726142291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78957131994345632492951049084856086426641927746218444242682797994373630711455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15791426398869126498590209816971217285328385549243688848536559598874726142291 + (7022043167323290610905225403264442089478449753056035211162698881950758825 : Int) * 5) * (78957131994345632492951049084856086426641927746218444242682797994373630711455 : Int) = (15826536614705742951644735943987539495775777798008969024592373093284479936416 : Int) * 5 * 15791426398869126498590209816971217285328385549243688848536559598874726142291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH3)) = N3.frac (15826536614705742951644735943987539495775777798008969024592373093284479936416) (78957131994345632492951049084856086426641927746218444242682797994373630711455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78957131994345632492951049084856086426641927746218444242682797994373630711455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78957131994345632492951049084856086426641927746218444242682797994373630711455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15826536614705742951644735943987539495775777798008969024592373093284479936416 : Int) * 78957131994345632492951049084856086426641927746218444242682797994373630711455 = (15826536614705742951644735943987539495775777798008969024592373093284479936416 : Int) * 78957131994345632492951049084856086426641927746218444242682797994373630711455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH3)) = q11EdgeS004G026082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 2 3 q11EdgeS004G026082P04LogH3 q11EdgeS004G026082P04LogH2 q11EdgeS004G026082P04LogH3_exact hBridge32
theorem q11EdgeS004G026082P04LogH1_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 1 5 = q11EdgeS004G026082P04LogH1 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH1 = N3.frac (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713) (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P04LogH2 = N3.frac (15826536614705742951644735943987539495775777798008969024592373093284479936416) (78957131994345632492951049084856086426641927746218444242682797994373630711455) := rfl
  have hInt19 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78957131994345632492951049084856086426641927746218444242682797994373630711455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16840382302999487002225 : Int) * (15826536614705742951644735943987539495775777798008969024592373093284479936416 : Int) * (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) = (53304985424812800835455139171164368739009244710652298600222259725676332851619949368079717290105120 : Int) * 5423280349307502004614769 * 78957131994345632492951049084856086426641927746218444242682797994373630711455 := rfl
  have hBridge23 : ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH2) = N3.frac (53304985424812800835455139171164368739009244710652298600222259725676332851619949368079717290105120) (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 + (53304985424812800835455139171164368739009244710652298600222259725676332851619949368079717290105120 : Int) * 3) * (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) = (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713 : Int) * 3 * 85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH2)) = N3.frac (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713) (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713 : Int) * 85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 = (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713 : Int) * 85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH2)) = q11EdgeS004G026082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 1 4 q11EdgeS004G026082P04LogH2 q11EdgeS004G026082P04LogH1 q11EdgeS004G026082P04LogH2_exact hBridge32
theorem q11EdgeS004G026082P04LogH0_exact : hsum (q11EdgeS004G026082P04LogY ^ 2) 0 6 = q11EdgeS004G026082P04LogH0 := by
  have hBridge1 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt2 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge6 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge8 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P04LogH0 = N3.frac (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476) (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P04LogH1 = N3.frac (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713) (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779) := rfl
  have hInt19 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16840382302999487002225 : Int) * (28600415810932367746161555223177583076752838106589441024700183040274030564147868209803175772934803713 : Int) * (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) = (481641936280852167772671967634027722829440755826684598458849532756207355669015112762476002548566992558824441579475169261425 : Int) * 5423280349307502004614769 * 85641332476522664835978300252019256124041486585636366178299882341645062693888744781305288166934095779 := rfl
  have hBridge23 : ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH1) = N3.frac (481641936280852167772671967634027722829440755826684598458849532756207355669015112762476002548566992558824441579475169261425) (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 + (481641936280852167772671967634027722829440755826684598458849532756207355669015112762476002548566992558824441579475169261425 : Int) * 1) * (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) = (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476 : Int) * 1 * 464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH1)) = N3.frac (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476) (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476 : Int) * 464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 = (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476 : Int) * 464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P04LogY ^ 2) * q11EdgeS004G026082P04LogH1)) = q11EdgeS004G026082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 0 5 q11EdgeS004G026082P04LogH1 q11EdgeS004G026082P04LogH0 q11EdgeS004G026082P04LogH1_exact hBridge32
theorem q11EdgeS004G026082P04LogP0_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P04LogP0 := by
  have hBridge1 : q11EdgeS004G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P04LogP1_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P04LogP1 := by
  have hBridge1 : q11EdgeS004G026082P04LogP1 = N3.frac (16840382302999487002225) (5423280349307502004614769) := rfl
  have hBridge2 : q11EdgeS004G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt4 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge8 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge10 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16840382302999487002225 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 1 * 5423280349307502004614769 := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogP0 * (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16840382302999487002225 : Int) * 5423280349307502004614769 = (16840382302999487002225 : Int) * 5423280349307502004614769 := rfl
  have hBridge19 : (q11EdgeS004G026082P04LogP0 * (q11EdgeS004G026082P04LogY ^ 2)) = q11EdgeS004G026082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 0 q11EdgeS004G026082P04LogP0 q11EdgeS004G026082P04LogP1 q11EdgeS004G026082P04LogP0_exact hBridge19
theorem q11EdgeS004G026082P04LogP2_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P04LogP2 := by
  have hBridge1 : q11EdgeS004G026082P04LogP2 = N3.frac (283598476111178305651696823511516717154950625) (29411969747184900958905325548590863415372092923361) := rfl
  have hBridge2 : q11EdgeS004G026082P04LogP1 = N3.frac (16840382302999487002225) (5423280349307502004614769) := rfl
  have hBridge3 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt4 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge8 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge10 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge9.trans hBridge8
  have hInt11 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29411969747184900958905325548590863415372092923361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16840382302999487002225 : Int) * (16840382302999487002225 : Int) * (29411969747184900958905325548590863415372092923361 : Int) = (283598476111178305651696823511516717154950625 : Int) * 5423280349307502004614769 * 5423280349307502004614769 := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogP1 * (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (283598476111178305651696823511516717154950625) (29411969747184900958905325548590863415372092923361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29411969747184900958905325548590863415372092923361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29411969747184900958905325548590863415372092923361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283598476111178305651696823511516717154950625 : Int) * 29411969747184900958905325548590863415372092923361 = (283598476111178305651696823511516717154950625 : Int) * 29411969747184900958905325548590863415372092923361 := rfl
  have hBridge19 : (q11EdgeS004G026082P04LogP1 * (q11EdgeS004G026082P04LogY ^ 2)) = q11EdgeS004G026082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 1 q11EdgeS004G026082P04LogP1 q11EdgeS004G026082P04LogP2 q11EdgeS004G026082P04LogP1_exact hBridge19
theorem q11EdgeS004G026082P04LogP3_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P04LogP3 := by
  have hBridge1 : q11EdgeS004G026082P04LogP3 = N3.frac (4775906758260309913587121643461232849869451038326013580999140140625) (159509357564334611096870806232032497831599854032764533823601612109845718609) := rfl
  have hBridge2 : q11EdgeS004G026082P04LogP2 = N3.frac (283598476111178305651696823511516717154950625) (29411969747184900958905325548590863415372092923361) := rfl
  have hBridge3 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt4 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge8 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge10 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge9.trans hBridge8
  have hInt11 : (29411969747184900958905325548590863415372092923361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (159509357564334611096870806232032497831599854032764533823601612109845718609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283598476111178305651696823511516717154950625 : Int) * (16840382302999487002225 : Int) * (159509357564334611096870806232032497831599854032764533823601612109845718609 : Int) = (4775906758260309913587121643461232849869451038326013580999140140625 : Int) * 29411969747184900958905325548590863415372092923361 * 5423280349307502004614769 := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogP2 * (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (4775906758260309913587121643461232849869451038326013580999140140625) (159509357564334611096870806232032497831599854032764533823601612109845718609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159509357564334611096870806232032497831599854032764533823601612109845718609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (159509357564334611096870806232032497831599854032764533823601612109845718609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4775906758260309913587121643461232849869451038326013580999140140625 : Int) * 159509357564334611096870806232032497831599854032764533823601612109845718609 = (4775906758260309913587121643461232849869451038326013580999140140625 : Int) * 159509357564334611096870806232032497831599854032764533823601612109845718609 := rfl
  have hBridge19 : (q11EdgeS004G026082P04LogP2 * (q11EdgeS004G026082P04LogY ^ 2)) = q11EdgeS004G026082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 2 q11EdgeS004G026082P04LogP2 q11EdgeS004G026082P04LogP3 q11EdgeS004G026082P04LogP2_exact hBridge19
theorem q11EdgeS004G026082P04LogP4_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P04LogP4 := by
  have hBridge1 : q11EdgeS004G026082P04LogP4 = N3.frac (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625) (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321) := rfl
  have hBridge2 : q11EdgeS004G026082P04LogP3 = N3.frac (4775906758260309913587121643461232849869451038326013580999140140625) (159509357564334611096870806232032497831599854032764533823601612109845718609) := rfl
  have hBridge3 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt4 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge8 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge10 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge9.trans hBridge8
  have hInt11 : (159509357564334611096870806232032497831599854032764533823601612109845718609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4775906758260309913587121643461232849869451038326013580999140140625 : Int) * (16840382302999487002225 : Int) * (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 : Int) = (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625 : Int) * 159509357564334611096870806232032497831599854032764533823601612109845718609 * 5423280349307502004614769 := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogP3 * (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625) (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625 : Int) * 865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 = (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625 : Int) * 865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 := rfl
  have hBridge19 : (q11EdgeS004G026082P04LogP3 * (q11EdgeS004G026082P04LogY ^ 2)) = q11EdgeS004G026082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 3 q11EdgeS004G026082P04LogP3 q11EdgeS004G026082P04LogP4 q11EdgeS004G026082P04LogP3_exact hBridge19
theorem q11EdgeS004G026082P04LogP5_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P04LogP5 := by
  have hBridge1 : q11EdgeS004G026082P04LogP5 = N3.frac (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625) (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849) := rfl
  have hBridge2 : q11EdgeS004G026082P04LogP4 = N3.frac (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625) (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321) := rfl
  have hBridge3 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt4 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge8 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge10 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge9.trans hBridge8
  have hInt11 : (865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80428095652582572106527427571396340715832009170399633916572443997706509018205946187890625 : Int) * (16840382302999487002225 : Int) * (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 : Int) = (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625 : Int) * 865063964409319846828063638909285415394358450359963294730301841834798613069583280619245335019536321 * 5423280349307502004614769 := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogP4 * (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625) (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625 : Int) * 4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 = (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625 : Int) * 4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 := rfl
  have hBridge19 : (q11EdgeS004G026082P04LogP4 * (q11EdgeS004G026082P04LogY ^ 2)) = q11EdgeS004G026082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 4 q11EdgeS004G026082P04LogP4 q11EdgeS004G026082P04LogP5 q11EdgeS004G026082P04LogP4_exact hBridge19
theorem q11EdgeS004G026082P04LogP6_exact : (q11EdgeS004G026082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P04LogP6 := by
  have hBridge1 : q11EdgeS004G026082P04LogP6 = N3.frac (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625) (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881) := rfl
  have hBridge2 : q11EdgeS004G026082P04LogP5 = N3.frac (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625) (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849) := rfl
  have hBridge3 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hInt4 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge8 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge10 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge9.trans hBridge8
  have hInt11 : (4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1354439878691701524114868660024962779556535119177701342718346969708375250858708185447694237064723217377431640625 : Int) * (16840382302999487002225 : Int) * (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 : Int) = (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625 : Int) * 4691484399075108620934192552130715152259305763969641071988738818326524153259870118859560535414859806100227662222912608524849 * 5423280349307502004614769 := rfl
  have hBridge15 : (q11EdgeS004G026082P04LogP5 * (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625) (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625 : Int) * 25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 = (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625 : Int) * 25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 := rfl
  have hBridge19 : (q11EdgeS004G026082P04LogP5 * (q11EdgeS004G026082P04LogY ^ 2)) = q11EdgeS004G026082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04LogY ^ 2) 5 q11EdgeS004G026082P04LogP5 q11EdgeS004G026082P04LogP6 q11EdgeS004G026082P04LogP5_exact hBridge19
def q11EdgeS004G026082P04LogPositive : QI := ⟨((110598697609 : Rat) / 137438953472), ((442394790437 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P04LogPositive_exact : logPos q11EdgeS004G026082P04LogArgument q11EdgeS004G026082P04LogK = q11EdgeS004G026082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P04LogArgument q11EdgeS004G026082P04LogK q11EdgeS004G026082P04LogDown q11EdgeS004G026082P04LogUp q11EdgeS004G026082P04LogY q11EdgeS004G026082P04LogH0 q11EdgeS004G026082P04LogP6 q11EdgeS004G026082P04LogPositive
    q11EdgeS004G026082P04LogDown_exact q11EdgeS004G026082P04LogUp_exact q11EdgeS004G026082P04LogY_exact q11EdgeS004G026082P04LogH0_exact q11EdgeS004G026082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P04LogDown = N3.frac (1229282126361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P04LogUp = N3.frac (614641063181) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P04LogY = N3.frac (129770498585) (2328793754137) := rfl
  have hBridge7 : q11EdgeS004G026082P04LogH0 = N3.frac (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476) (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051) := rfl
  have hBridge8 : q11EdgeS004G026082P04LogP6 = N3.frac (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625) (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1229282126361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1229282126360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2328793754137 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328793754136 rfl
  have hInt15 : (0 : Int) * 2328793754137 ≤ (129770498585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129770498585 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G026082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129770498585 : Int) * (464938597444716605640257734628574827796500711388821150725343992547082098528396156879858969008619687796481363001647823413221476 : Int) * (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) = (60335313601811480887965069370652775191132414235234508525021324308469368012958064058697176352732640047996426485384210220913787421549611460 : Int) * 2328793754137 * 464456955508435753472485062660940800073671270632994466126885143014325891172727141767096493006071120803922538560068348243960051 := rfl
  have hBridge21 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0) = N3.frac (60335313601811480887965069370652775191132414235234508525021324308469368012958064058697176352732640047996426485384210220913787421549611460) (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (60335313601811480887965069370652775191132414235234508525021324308469368012958064058697176352732640047996426485384210220913787421549611460 : Int) * (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) = (120670627203622961775930138741305550382264828470469017050042648616938736025916128117394352705465280095992852970768420441827574843099222920 : Int) * 1 * 1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) = N3.frac (120670627203622961775930138741305550382264828470469017050042648616938736025916128117394352705465280095992852970768420441827574843099222920) (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59252047103725398883272402129345429494165283634510203505925858862366745763100217965687453809713966784718391673800381794874531000542829934200412089597397791872697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129770498585 : Int) * (22809285363596502315018021808660871694610554171647787286130540701472170620997036490752036577881342580993627346832000395608144775390625 : Int) * (59252047103725398883272402129345429494165283634510203505925858862366745763100217965687453809713966784718391673800381794874531000542829934200412089597397791872697 : Int) = (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * 2328793754137 * 25443235150586751216287407310142611578249597902472735931808538352730817230101560983988941063995777901313870537511060986483355041407677312727608894881 := rfl
  have hBridge31 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) = N3.frac (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625) (59252047103725398883272402129345429494165283634510203505925858862366745763100217965687453809713966784718391673800381794874531000542829934200412089597397791872697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2328793754137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (129770498585 : Int) * (129770498585 : Int) * (5423280349307502004614769 : Int) = (16840382302999487002225 : Int) * 2328793754137 * 2328793754137 := rfl
  have hBridge36 : (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) = N3.frac (16840382302999487002225) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G026082P04LogY ^ 2) = (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogY) := pow_two q11EdgeS004G026082P04LogY
  have hBridge38 : (q11EdgeS004G026082P04LogY ^ 2) = N3.frac (16840382302999487002225) (5423280349307502004614769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5423280349307502004614769 - (16840382302999487002225 : Int) * 1) * (5423280349307502004614769 : Int) = (5406439967004502517612544 : Int) * 1 * 5423280349307502004614769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2)) = N3.frac (5406439967004502517612544) (5423280349307502004614769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59252047103725398883272402129345429494165283634510203505925858862366745763100217965687453809713966784718391673800381794874531000542829934200412089597397791872697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5423280349307502004614769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59068057514179381473626685284335076195751881756047264536065293240114481617073970651470621805264031416638143462839804134369191765711718200298226633642705023926272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5406439967004502517612544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * 5423280349307502004614769 * (59068057514179381473626685284335076195751881756047264536065293240114481617073970651470621805264031416638143462839804134369191765711718200298226633642705023926272 : Int) = (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * 59252047103725398883272402129345429494165283634510203505925858862366745763100217965687453809713966784718391673800381794874531000542829934200412089597397791872697 * (5406439967004502517612544 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))) = N3.frac (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625) (59068057514179381473626685284335076195751881756047264536065293240114481617073970651470621805264031416638143462839804134369191765711718200298226633642705023926272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59068057514179381473626685284335076195751881756047264536065293240114481617073970651470621805264031416638143462839804134369191765711718200298226633642705023926272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * (29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 : Int) = (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * 1 * 59068057514179381473626685284335076195751881756047264536065293240114481617073970651470621805264031416638143462839804134369191765711718200298226633642705023926272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2)))) = N3.frac (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625) (29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G026082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G026082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G026082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((614641063181 : Int) * 1099511627776 - (1229282126361 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G026082P04LogUp - q11EdgeS004G026082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1229282126361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1229282126361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1229282126361 : Int) = (1 : Int) * 1099511627776 * (1229282126361 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G026082P04LogUp - q11EdgeS004G026082P04LogDown) / q11EdgeS004G026082P04LogDown) = N3.frac (1) (1229282126361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((120670627203622961775930138741305550382264828470469017050042648616938736025916128117394352705465280095992852970768420441827574843099222920 : Int) * 29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 - (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * 1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987) * (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) = (36244361208731520183004495106575071802726961502487740437341994739654197984805778858923114970980751802815683895306202412465003355384486076887951441463059547817485 : Int) * 1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 * 29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) = N3.frac (36244361208731520183004495106575071802726961502487740437341994739654197984805778858923114970980751802815683895306202412465003355384486076887951441463059547817485) (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G026082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((36244361208731520183004495106575071802726961502487740437341994739654197984805778858923114970980751802815683895306202412465003355384486076887951441463059547817485 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496) * (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 : Int) = (124659575275333039910866014035126054556576216104448158605765588332154707252877475536426918731579527801852310020927547226617523722082999742789608512381435440580983172121616457841 : Int) * 324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogK : Rat) * L2.lo)) = N3.frac (124659575275333039910866014035126054556576216104448158605765588332154707252877475536426918731579527801852310020927547226617523722082999742789608512381435440580983172121616457841) (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((120670627203622961775930138741305550382264828470469017050042648616938736025916128117394352705465280095992852970768420441827574843099222920 : Int) * 29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 + (2959972334001461114181995423370324790990325472257885027133184322225679224988974495212330528315819009704733765506079411570986191789304244384765625 : Int) * 1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987) * (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) = (36244361208731585302395843138719583806626275649633142224502384413124794914860867823866064728419646474087306843324415916607844489131540638584170806156436012661235 : Int) * 1081624457053531679901662723008828008559877284509454103109574934386542132476493349984150454049935329749786010048648710986360398703743980987 * 29534028757089690736813342642167538097875940878023632268032646620057240808536985325735310902632015708319071731419902067184595882855859100149113316821352511963136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) = N3.frac (36244361208731585302395843138719583806626275649633142224502384413124794914860867823866064728419646474087306843324415916607844489131540638584170806156436012661235) (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1229282126361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((36244361208731585302395843138719583806626275649633142224502384413124794914860867823866064728419646474087306843324415916607844489131540638584170806156436012661235 : Int) * 1229282126361 + (1 : Int) * 324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496) * (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) = (36244361208995865006266345543639197354222803892324184698869894757696166221393933454103228158930204813983514373546797813207013830723944482253623673916564627126771 : Int) * 324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 * 1229282126361 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogUp - q11EdgeS004G026082P04LogDown) / q11EdgeS004G026082P04LogDown)) = N3.frac (36244361208995865006266345543639197354222803892324184698869894757696166221393933454103228158930204813983514373546797813207013830723944482253623673916564627126771) (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G026082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((36244361208995865006266345543639197354222803892324184698869894757696166221393933454103228158930204813983514373546797813207013830723944482253623673916564627126771 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496) * (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 : Int) = (124659575275459089345330814275352853639141900021923042248250508532359665306245335237583889154726424092512652665699861094917732893561784937236507348119102299926860937054742372239 : Int) * 324874316327986598104946769063842919076635349658259954948359112820629648893906838583088419928952172791509789045618922739030554711414450101640246485034877631594496 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogUp - q11EdgeS004G026082P04LogDown) / q11EdgeS004G026082P04LogDown)) + ((q11EdgeS004G026082P04LogK : Rat) * L2.hi)) = N3.frac (124659575275459089345330814275352853639141900021923042248250508532359665306245335237583889154726424092512652665699861094917732893561784937236507348119102299926860937054742372239) (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (884789580872 : Int) * 154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 ≤ (124659575275333039910866014035126054556576216104448158605765588332154707252877475536426918731579527801852310020927547226617523722082999742789608512381435440580983172121616457841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123085641625798103070176808941942226584618359095134212185426436336517364007771062627727961551034126648816098506723082192051835809350655533093070808326089673902494997109188591616 rfl
  have hInt114 : (124659575275333039910866014035126054556576216104448158605765588332154707252877475536426918731579527801852310020927547226617523722082999742789608512381435440580983172121616457841 : Int) * 1099511627776 < ((884789580872 : Int)+1) * 154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31826504145222117736396471899810263972401518175688291356691213133158486333027715230571494057787824641080765929244803177740413255769302439261935640913105974097505002890811408383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogK : Rat) * L2.lo))) = N3.frac (884789580872) 1099511627776 := root129_rdn_cert (884789580872 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((884789580874 : Int)-1) * 154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 < (124659575275459089345330814275352853639141900021923042248250508532359665306245335237583889154726424092512652665699861094917732893561784937236507348119102299926860937054742372239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106766314723414629770047222790088282569112247169102347504126024951137212607265745212359954848421942642434992303497469196183008941589112437859394594882593943048460920822603710463 rfl
  have hInt118 : (124659575275459089345330814275352853639141900021923042248250508532359665306245335237583889154726424092512652665699861094917732893561784937236507348119102299926860937054742372239 : Int) * 1099511627776 ≤ (884789580874 : Int) * 154912145771020220806573280841752490557019877270822503542117649469675850340798777858299455608821951289896864435967885369792249065119957972355006449239195648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48145831047605591036526058051664207987907630101720156037991624518538637733533032645939500760400008647461872132470416173609240123530845534495611854356601704951539079177396289536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogUp - q11EdgeS004G026082P04LogDown) / q11EdgeS004G026082P04LogDown)) + ((q11EdgeS004G026082P04LogK : Rat) * L2.hi))) = N3.frac (884789580874) 1099511627776 := root129_rup_cert (884789580874 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G026082P04LogPositive.lo = N3.frac (110598697609) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G026082P04LogPositive.hi = N3.frac (442394790437) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (884789580872 : Int) * 137438953472 = (110598697609 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogK : Rat) * L2.lo))) = q11EdgeS004G026082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (884789580874 : Int) * 549755813888 = (442394790437 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G026082P04LogY * q11EdgeS004G026082P04LogP6) / ((1 : Rat) - (q11EdgeS004G026082P04LogY ^ 2))))) + ((q11EdgeS004G026082P04LogUp - q11EdgeS004G026082P04LogDown) / q11EdgeS004G026082P04LogDown)) + ((q11EdgeS004G026082P04LogK : Rat) * L2.hi))) = q11EdgeS004G026082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G026082P04LogValue : QI := ⟨((110598697609 : Rat) / 137438953472), ((442394790437 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P04LogValue_exact : logI q11EdgeS004G026082P04LogArgument = q11EdgeS004G026082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P04LogArgument q11EdgeS004G026082P04LogK q11EdgeS004G026082P04LogPositive q11EdgeS004G026082P04LogValue q11EdgeS004G026082P04LogK_exact q11EdgeS004G026082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P04LogArgument = N3.frac (80910043074733345697391891118467478412101961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (80910043074733345697391891118467478412101961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80910043074733345697391891118467478412101960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P04LogPositive.lo = N3.frac (110598697609) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G026082P04LogPositive.hi = N3.frac (442394790437) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G026082P04LogValue.lo = N3.frac (110598697609) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G026082P04LogValue.hi = N3.frac (442394790437) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (110598697609 : Int) * 137438953472 = (110598697609 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G026082P04LogPositive.lo = q11EdgeS004G026082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (442394790437 : Int) * 549755813888 = (442394790437 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G026082P04LogPositive.hi = q11EdgeS004G026082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P04AtanMagnitude : Rat := ((7367988831396672610531 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082P04AtanReduced : Rat := ((5159727091150000000000 : Rat) / 7367988831396672610531)
def q11EdgeS004G026082P04AtanRatio : Rat := ((-1465058129590017831593 : Rat) / 44951136599036690442124)
def q11EdgeS004G026082P04AtanDown : Rat := ((-35835544343 : Rat) / 1099511627776)
def q11EdgeS004G026082P04AtanUp : Rat := ((-17917772171 : Rat) / 549755813888)
def q11EdgeS004G026082P04AtanIndex : Nat := 3
theorem q11EdgeS004G026082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P04AtanArgument = q11EdgeS004G026082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P04AtanArgument = N3.frac (7367988831396672610531) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (7367988831396672610531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7367988831396672610531 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P04AtanMagnitude = N3.frac (7367988831396672610531) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7367988831396672610531 : Int) * 5159727091150000000000 = (7367988831396672610531 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P04AtanArgument = q11EdgeS004G026082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P04AtanMagnitude = q11EdgeS004G026082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P04AtanMagnitude = N3.frac (7367988831396672610531) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (7367988831396672610531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2208261740246672610530 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (7367988831396672610531 : Int) = (5159727091150000000000 : Int) * 1 * (7367988831396672610531 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P04AtanMagnitude) = N3.frac (5159727091150000000000) (7367988831396672610531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P04AtanReduced = N3.frac (5159727091150000000000) (7367988831396672610531) := rfl
  have hInt14 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 7367988831396672610531 = (5159727091150000000000 : Int) * 7367988831396672610531 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P04AtanMagnitude) = q11EdgeS004G026082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P04AtanIndex_exact : atIdx q11EdgeS004G026082P04AtanReduced = q11EdgeS004G026082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P04AtanReduced = N3.frac (5159727091150000000000) (7367988831396672610531) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7367988831396672610531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7367988831396672610530 rfl
  have hInt12 : (1 : Int) * 7367988831396672610531 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33909827897803327389469 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7367988831396672610531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7367988831396672610530 rfl
  have hInt24 : (3 : Int) * 7367988831396672610531 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19173850235009982168407 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7367988831396672610531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7367988831396672610530 rfl
  have hInt36 : (5 : Int) * 7367988831396672610531 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4437872572216636947345 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G026082P04AtanIndex]
theorem q11EdgeS004G026082P04AtanRatio_exact : (q11EdgeS004G026082P04AtanReduced - (q11EdgeS004G026082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P04AtanReduced * ((q11EdgeS004G026082P04AtanIndex : Rat) / 4)) = q11EdgeS004G026082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P04AtanReduced = N3.frac (5159727091150000000000) (7367988831396672610531) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G026082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29471955325586690442124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (3 : Int) * 7367988831396672610531) * (29471955325586690442124 : Int) = (-1465058129590017831593 : Int) * 7367988831396672610531 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082P04AtanReduced - ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1465058129590017831593) (29471955325586690442124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (3 : Int) * (7367988831396672610531 : Int) = (3869795318362500000000 : Int) * 7367988831396672610531 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082P04AtanReduced * ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3869795318362500000000) (7367988831396672610531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7367988831396672610531 + (3869795318362500000000 : Int) * 1) * (7367988831396672610531 : Int) = (11237784149759172610531 : Int) * 1 * 7367988831396672610531 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P04AtanReduced * ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11237784149759172610531) (7367988831396672610531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29471955325586690442124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7367988831396672610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44951136599036690442124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11237784149759172610531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1465058129590017831593 : Int) * 7367988831396672610531 * (44951136599036690442124 : Int) = (-1465058129590017831593 : Int) * 29471955325586690442124 * (11237784149759172610531 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P04AtanReduced - ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P04AtanReduced * ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1465058129590017831593) (44951136599036690442124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P04AtanRatio = N3.frac (-1465058129590017831593) (44951136599036690442124) := rfl
  have hInt35 : (44951136599036690442124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44951136599036690442124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1465058129590017831593 : Int) * 44951136599036690442124 = (-1465058129590017831593 : Int) * 44951136599036690442124 := rfl
  have hBridge38 : ((q11EdgeS004G026082P04AtanReduced - ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P04AtanReduced * ((q11EdgeS004G026082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P04AtanDown_exact : rdn q11EdgeS004G026082P04AtanRatio = q11EdgeS004G026082P04AtanDown := by
  have hBridge1 : q11EdgeS004G026082P04AtanRatio = N3.frac (-1465058129590017831593) (44951136599036690442124) := rfl
  have hInt2 : 0 < (44951136599036690442124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-35835544343 : Int) * 44951136599036690442124 ≤ (-1465058129590017831593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11047073887013607977364 rfl
  have hInt4 : (-1465058129590017831593 : Int) * 1099511627776 < ((-35835544343 : Int)+1) * 44951136599036690442124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33904062712023082464759 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P04AtanRatio) = N3.frac (-35835544343) 1099511627776 := root129_rdn_cert (-35835544343 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35835544343 : Int) * 1099511627776 = (-35835544343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P04AtanRatio) = q11EdgeS004G026082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P04AtanUp_exact : rup q11EdgeS004G026082P04AtanRatio = q11EdgeS004G026082P04AtanUp := by
  have hBridge1 : q11EdgeS004G026082P04AtanRatio = N3.frac (-1465058129590017831593) (44951136599036690442124) := rfl
  have hInt2 : 0 < (44951136599036690442124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-35835544342 : Int)-1) * 44951136599036690442124 < (-1465058129590017831593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11047073887013607977363 rfl
  have hInt4 : (-1465058129590017831593 : Int) * 1099511627776 ≤ (-35835544342 : Int) * 44951136599036690442124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33904062712023082464760 rfl
  have hBridge5 : (rup q11EdgeS004G026082P04AtanRatio) = N3.frac (-35835544342) 1099511627776 := root129_rup_cert (-35835544342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P04AtanUp = N3.frac (-17917772171) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35835544342 : Int) * 549755813888 = (-17917772171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P04AtanRatio) = q11EdgeS004G026082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P04AtanH0 : Rat := ((8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G026082P04AtanH1 : Rat := ((2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G026082P04AtanH2 : Rat := ((1223496746847961061369728622163278711049273207675835787041508245556446828213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G026082P04AtanH3 : Rat := ((144569224576862509041565401468090774342689610379039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G026082P04AtanH4 : Rat := ((13286626339615688848053095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P04AtanP1 : Rat := ((1284186238359119301649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082P04AtanP2 : Rat := ((1649134294790944774084599685740865454119201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082P04AtanP3 : Rat := ((2117795566576602322168202149885731762778482800819994713521862449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082P04AtanP4 : Rat := ((2719643922255626739831585233685506469900432671131078801651762335210619921978716878401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082P04AtanP5 : Rat := ((3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082P04AtanP6 : Rat := ((4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082P04AtanH6_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 6 0 = q11EdgeS004G026082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P04AtanH5_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 5 1 = q11EdgeS004G026082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1284186238359119301649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH6)) = q11EdgeS004G026082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P04AtanDown ^ 2) 5 0 q11EdgeS004G026082P04AtanH6 q11EdgeS004G026082P04AtanH5 q11EdgeS004G026082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_96f4d0922b6d99d7 : q11EdgeS004G026082P04AtanH4 = N3.frac (13286626339615688848053095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanH4_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 4 2 = q11EdgeS004G026082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH4 = N3.frac (13286626339615688848053095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_96f4d0922b6d99d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1284186238359119301649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1284186238359119301649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH5) = N3.frac (-1284186238359119301649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1284186238359119301649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286626339615688848053095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH5)) = N3.frac (13286626339615688848053095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286626339615688848053095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286626339615688848053095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH5)) = q11EdgeS004G026082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P04AtanDown ^ 2) 4 1 q11EdgeS004G026082P04AtanH5 q11EdgeS004G026082P04AtanH4 q11EdgeS004G026082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ec1bc5cdd5bac19 : q11EdgeS004G026082P04AtanH3 = N3.frac (144569224576862509041565401468090774342689610379039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanH3_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 3 3 = q11EdgeS004G026082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH3 = N3.frac (144569224576862509041565401468090774342689610379039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ec1bc5cdd5bac19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P04AtanH4 = N3.frac (13286626339615688848053095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_96f4d0922b6d99d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1284186238359119301649 : Int) * (13286626339615688848053095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17062502699554265799913852974463514749673053655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH4) = N3.frac (-17062502699554265799913852974463514749673053655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17062502699554265799913852974463514749673053655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144569224576862509041565401468090774342689610379039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH4)) = N3.frac (144569224576862509041565401468090774342689610379039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144569224576862509041565401468090774342689610379039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144569224576862509041565401468090774342689610379039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH4)) = q11EdgeS004G026082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P04AtanDown ^ 2) 3 2 q11EdgeS004G026082P04AtanH4 q11EdgeS004G026082P04AtanH3 q11EdgeS004G026082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_329be5f76d91cdd4 : q11EdgeS004G026082P04AtanH2 = N3.frac (1223496746847961061369728622163278711049273207675835787041508245556446828213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanH2_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 2 4 = q11EdgeS004G026082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH2 = N3.frac (1223496746847961061369728622163278711049273207675835787041508245556446828213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_329be5f76d91cdd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P04AtanH3 = N3.frac (144569224576862509041565401468090774342689610379039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ec1bc5cdd5bac19
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1284186238359119301649 : Int) * (144569224576862509041565401468090774342689610379039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-185653808691855806299309170312764083834626571793630187352970387867735311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH3) = N3.frac (-185653808691855806299309170312764083834626571793630187352970387867735311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-185653808691855806299309170312764083834626571793630187352970387867735311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223496746847961061369728622163278711049273207675835787041508245556446828213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH3)) = N3.frac (1223496746847961061369728622163278711049273207675835787041508245556446828213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223496746847961061369728622163278711049273207675835787041508245556446828213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223496746847961061369728622163278711049273207675835787041508245556446828213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH3)) = q11EdgeS004G026082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P04AtanDown ^ 2) 2 3 q11EdgeS004G026082P04AtanH3 q11EdgeS004G026082P04AtanH2 q11EdgeS004G026082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_799509a15121e778 : q11EdgeS004G026082P04AtanH1 = N3.frac (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanH1_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 1 5 = q11EdgeS004G026082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH1 = N3.frac (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_799509a15121e778
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P04AtanH2 = N3.frac (1223496746847961061369728622163278711049273207675835787041508245556446828213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_329be5f76d91cdd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1284186238359119301649 : Int) * (1223496746847961061369728622163278711049273207675835787041508245556446828213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1571197684979302770668742044715426083867778827563588137236155917921862393889791125051653630623237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH2) = N3.frac (-1571197684979302770668742044715426083867778827563588137236155917921862393889791125051653630623237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1571197684979302770668742044715426083867778827563588137236155917921862393889791125051653630623237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH2)) = N3.frac (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH2)) = q11EdgeS004G026082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P04AtanDown ^ 2) 1 4 q11EdgeS004G026082P04AtanH2 q11EdgeS004G026082P04AtanH1 q11EdgeS004G026082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26271c766367b0d5 : q11EdgeS004G026082P04AtanH0 = N3.frac (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanH0_exact : hsum (-q11EdgeS004G026082P04AtanDown ^ 2) 0 6 = q11EdgeS004G026082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge8 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (-1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P04AtanH0 = N3.frac (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26271c766367b0d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P04AtanH1 = N3.frac (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_799509a15121e778
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1284186238359119301649 : Int) * (2465493828803671842395581328581117266282255944494370361151596901116741920882750044151469556781122043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3166153245709009805892404287341693217947288944228822015573067762646292204745509285142785597760576169827364334428800148907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH1) = N3.frac (-3166153245709009805892404287341693217947288944228822015573067762646292204745509285142785597760576169827364334428800148907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3166153245709009805892404287341693217947288944228822015573067762646292204745509285142785597760576169827364334428800148907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH1)) = N3.frac (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P04AtanDown ^ 2)) * q11EdgeS004G026082P04AtanH1)) = q11EdgeS004G026082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P04AtanDown ^ 2) 0 5 q11EdgeS004G026082P04AtanH1 q11EdgeS004G026082P04AtanH0 q11EdgeS004G026082P04AtanH1_exact hBridge33
theorem q11EdgeS004G026082P04AtanP0_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92018cfe6c356e31 : q11EdgeS004G026082P04AtanP1 = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanP1_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP1 = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92018cfe6c356e31
  have hBridge2 : q11EdgeS004G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge10 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1284186238359119301649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04AtanP0 * (q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1284186238359119301649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1284186238359119301649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P04AtanP0 * (q11EdgeS004G026082P04AtanDown ^ 2)) = q11EdgeS004G026082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04AtanDown ^ 2) 0 q11EdgeS004G026082P04AtanP0 q11EdgeS004G026082P04AtanP1 q11EdgeS004G026082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7bbbc66e87adbd5a : q11EdgeS004G026082P04AtanP2 = N3.frac (1649134294790944774084599685740865454119201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanP2_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP2 = N3.frac (1649134294790944774084599685740865454119201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7bbbc66e87adbd5a
  have hBridge2 : q11EdgeS004G026082P04AtanP1 = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92018cfe6c356e31
  have hBridge3 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge10 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1284186238359119301649 : Int) * (1284186238359119301649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1649134294790944774084599685740865454119201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04AtanP1 * (q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (1649134294790944774084599685740865454119201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1649134294790944774084599685740865454119201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1649134294790944774084599685740865454119201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P04AtanP1 * (q11EdgeS004G026082P04AtanDown ^ 2)) = q11EdgeS004G026082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04AtanDown ^ 2) 1 q11EdgeS004G026082P04AtanP1 q11EdgeS004G026082P04AtanP2 q11EdgeS004G026082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e2343e631d0bdb7 : q11EdgeS004G026082P04AtanP3 = N3.frac (2117795566576602322168202149885731762778482800819994713521862449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanP3_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP3 = N3.frac (2117795566576602322168202149885731762778482800819994713521862449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e2343e631d0bdb7
  have hBridge2 : q11EdgeS004G026082P04AtanP2 = N3.frac (1649134294790944774084599685740865454119201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7bbbc66e87adbd5a
  have hBridge3 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge10 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1649134294790944774084599685740865454119201 : Int) * (1284186238359119301649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2117795566576602322168202149885731762778482800819994713521862449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04AtanP2 * (q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (2117795566576602322168202149885731762778482800819994713521862449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2117795566576602322168202149885731762778482800819994713521862449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2117795566576602322168202149885731762778482800819994713521862449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P04AtanP2 * (q11EdgeS004G026082P04AtanDown ^ 2)) = q11EdgeS004G026082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04AtanDown ^ 2) 2 q11EdgeS004G026082P04AtanP2 q11EdgeS004G026082P04AtanP3 q11EdgeS004G026082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bda9c9d70f755d41 : q11EdgeS004G026082P04AtanP4 = N3.frac (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanP4_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP4 = N3.frac (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bda9c9d70f755d41
  have hBridge2 : q11EdgeS004G026082P04AtanP3 = N3.frac (2117795566576602322168202149885731762778482800819994713521862449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e2343e631d0bdb7
  have hBridge3 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge10 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2117795566576602322168202149885731762778482800819994713521862449 : Int) * (1284186238359119301649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04AtanP3 * (q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P04AtanP3 * (q11EdgeS004G026082P04AtanDown ^ 2)) = q11EdgeS004G026082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04AtanDown ^ 2) 3 q11EdgeS004G026082P04AtanP3 q11EdgeS004G026082P04AtanP4 q11EdgeS004G026082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23fa9498cfa97682 : q11EdgeS004G026082P04AtanP5 = N3.frac (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanP5_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP5 = N3.frac (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23fa9498cfa97682
  have hBridge2 : q11EdgeS004G026082P04AtanP4 = N3.frac (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bda9c9d70f755d41
  have hBridge3 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge10 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2719643922255626739831585233685506469900432671131078801651762335210619921978716878401 : Int) * (1284186238359119301649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04AtanP4 * (q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P04AtanP4 * (q11EdgeS004G026082P04AtanDown ^ 2)) = q11EdgeS004G026082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04AtanDown ^ 2) 4 q11EdgeS004G026082P04AtanP4 q11EdgeS004G026082P04AtanP5 q11EdgeS004G026082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ff282b61aeddc2b : q11EdgeS004G026082P04AtanP6 = N3.frac (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanP6_exact : (q11EdgeS004G026082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P04AtanP6 = N3.frac (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ff282b61aeddc2b
  have hBridge2 : q11EdgeS004G026082P04AtanP5 = N3.frac (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23fa9498cfa97682
  have hBridge3 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35835544343 : Int) * (-35835544343 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1284186238359119301649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P04AtanDown ^ 2) = (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanDown) := pow_two q11EdgeS004G026082P04AtanDown
  have hBridge10 : (q11EdgeS004G026082P04AtanDown ^ 2) = N3.frac (1284186238359119301649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3492529298197694403450916118492070929699856420475625910594261561513389612764661213850247317050456371783249 : Int) * (1284186238359119301649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P04AtanP5 * (q11EdgeS004G026082P04AtanDown ^ 2)) = N3.frac (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P04AtanP5 * (q11EdgeS004G026082P04AtanDown ^ 2)) = q11EdgeS004G026082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P04AtanDown ^ 2) 5 q11EdgeS004G026082P04AtanP5 q11EdgeS004G026082P04AtanP6 q11EdgeS004G026082P04AtanP5_exact hBridge19
def q11EdgeS004G026082P04AtanSeries : QI := ⟨((-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967 : Rat) / (45045 * 2 ^ 520)), ((-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G026082P04AtanShifted : QI := ⟨((9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082P04AtanPositive : QI := ⟨((14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G026082P04AtanValue : QI := ⟨((263848684545 : Rat) / 274877906944), ((527697369091 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f4e37bec800454d4 : q11EdgeS004G026082P04AtanSeries.lo = N3.frac (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f1f37c8f17ac6a5 : q11EdgeS004G026082P04AtanSeries.hi = N3.frac (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanSeries_exact : atser q11EdgeS004G026082P04AtanRatio = q11EdgeS004G026082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P04AtanRatio q11EdgeS004G026082P04AtanDown q11EdgeS004G026082P04AtanUp q11EdgeS004G026082P04AtanH0 q11EdgeS004G026082P04AtanP6 q11EdgeS004G026082P04AtanSeries
    q11EdgeS004G026082P04AtanDown_exact q11EdgeS004G026082P04AtanUp_exact q11EdgeS004G026082P04AtanH0_exact q11EdgeS004G026082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P04AtanDown = N3.frac (-35835544343) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P04AtanUp = N3.frac (-17917772171) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P04AtanH0 = N3.frac (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26271c766367b0d5
  have hBridge7 : q11EdgeS004G026082P04AtanP6 = N3.frac (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ff282b61aeddc2b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-35835544343 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35835544342 rfl
  have hBridge11 : q11EdgeS004G026082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-35835544343 : Int) * (8944329674325429253351867526703094451334483283209030649942661602650697718083609230106578363517917009755577126551141264398933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-320524922662699668621000230135030477806114131220429445194066360269232524416274091546968379561850688478089947710079945437625050763386019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanH0) = N3.frac (-320524922662699668621000230135030477806114131220429445194066360269232524416274091546968379561850688478089947710079945437625050763386019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082P04AtanDown) = N3.frac (35835544343) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-35835544343) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (35835544343 : Int) * (4485058061811512038798714276369103452162571332968326819718144780506666316002059796857758268756596287228555667458804689676277601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) = N3.frac (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) / (13 : Rat)) = N3.frac (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-320524922662699668621000230135030477806114131220429445194066360269232524416274091546968379561850688478089947710079945437625050763386019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanH0) - (((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) / (13 : Rat))) = N3.frac (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-320524922662699668621000230135030477806114131220429445194066360269232524416274091546968379561850688478089947710079945437625050763386019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (160724497054976074574249661902212163795126204247487093562525744043540642774196264329633768503601917724728071197063957582670600285813161143 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5037381112879957741701984381672948506200049906529762690888625442354388479700597318193962115458185898195352057508161573592240124401010221284453902946698884232977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanH0) + (((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) / (13 : Rat))) = N3.frac (-5037381112879957741701984381672948506200049906529762690888625442354388479700597318193962115458185898195352057508161573592240124401010221284453902946698884232977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17917772171 : Int) * 1099511627776 - (-35835544343 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G026082P04AtanUp - q11EdgeS004G026082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5037381112879957741701984381672948506200049906529762690888625442354388479700597318193962115458185898195352057508161573592240124401010221284453902946698884232977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanH0) + (((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P04AtanUp - q11EdgeS004G026082P04AtanDown)) = N3.frac (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082P04AtanSeries.lo = N3.frac (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4e37bec800454d4
  have hBridge53 : q11EdgeS004G026082P04AtanSeries.hi = N3.frac (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f1f37c8f17ac6a5
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanH0) - (((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) / (13 : Rat))) = q11EdgeS004G026082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082P04AtanDown * q11EdgeS004G026082P04AtanH0) + (((-q11EdgeS004G026082P04AtanDown) * q11EdgeS004G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P04AtanUp - q11EdgeS004G026082P04AtanDown)) = q11EdgeS004G026082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_16b4c767bbf04154 : q11EdgeS004G026082P04AtanShifted.lo = N3.frac (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15dc927e258b41c6 : q11EdgeS004G026082P04AtanShifted.hi = N3.frac (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanShifted_exact : atanS q11EdgeS004G026082P04AtanReduced = q11EdgeS004G026082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P04AtanReduced q11EdgeS004G026082P04AtanRatio q11EdgeS004G026082P04AtanIndex q11EdgeS004G026082P04AtanSeries q11EdgeS004G026082P04AtanShifted
    q11EdgeS004G026082P04AtanIndex_exact q11EdgeS004G026082P04AtanRatio_exact q11EdgeS004G026082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P04AtanSeries.lo = N3.frac (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4e37bec800454d4
  have hBridge9 : q11EdgeS004G026082P04AtanSeries.hi = N3.frac (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f1f37c8f17ac6a5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5037381112879957742815805146263932702999600063512092985988850037789474038088900724415698769883366009999714073238122863424605657796663447332361162927384090953967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G026082P04AtanSeries.lo) = N3.frac (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5037381112739338578253000511610364458984016730287317087552281816863937754454272448218825773099866709782857061667267169479876363072684767219980362135077043255057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G026082P04AtanSeries.hi) = N3.frac (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P04AtanShifted.lo = N3.frac (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16b4c767bbf04154
  have hBridge21 : q11EdgeS004G026082P04AtanShifted.hi = N3.frac (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15dc927e258b41c6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G026082P04AtanSeries.lo) = q11EdgeS004G026082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G026082P04AtanSeries.hi) = q11EdgeS004G026082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_01f7b102d2ead0d8 : q11EdgeS004G026082P04AtanPositive.lo = N3.frac (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_995e2417e9c34cfc : q11EdgeS004G026082P04AtanPositive.hi = N3.frac (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P04AtanPositive_exact : atanP q11EdgeS004G026082P04AtanMagnitude = q11EdgeS004G026082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P04AtanMagnitude q11EdgeS004G026082P04AtanReduced q11EdgeS004G026082P04AtanShifted q11EdgeS004G026082P04AtanPositive
    q11EdgeS004G026082P04AtanReduced_exact q11EdgeS004G026082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P04AtanMagnitude = N3.frac (7367988831396672610531) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (7367988831396672610531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2208261740246672610530 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P04AtanShifted.lo = N3.frac (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16b4c767bbf04154
  have hBridge24 : q11EdgeS004G026082P04AtanShifted.hi = N3.frac (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15dc927e258b41c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9008014023894789004505830670868170622805517197031600664567844257922980231452688780033324172459439825315101888147188434955422842462434888326702257721049410243063679570202607551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P04AtanShifted.hi) = N3.frac (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9008014023881378515927280614415051354262153321263693848354949906204743891910517771021447170398399613766221562727032594638726155632172388733203848376659431280243750585352044609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P04AtanShifted.lo) = N3.frac (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P04AtanPositive.lo = N3.frac (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f7b102d2ead0d8
  have hBridge46 : q11EdgeS004G026082P04AtanPositive.hi = N3.frac (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995e2417e9c34cfc
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P04AtanShifted.hi) = q11EdgeS004G026082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P04AtanShifted.lo) = q11EdgeS004G026082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P04AtanValue_exact : atanI q11EdgeS004G026082P04AtanArgument = q11EdgeS004G026082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P04AtanArgument q11EdgeS004G026082P04AtanMagnitude q11EdgeS004G026082P04AtanPositive q11EdgeS004G026082P04AtanValue
    q11EdgeS004G026082P04AtanMagnitude_exact q11EdgeS004G026082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P04AtanArgument = N3.frac (7367988831396672610531) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (7367988831396672610531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7367988831396672610531 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P04AtanPositive.lo = N3.frac (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f7b102d2ead0d8
  have hBridge10 : q11EdgeS004G026082P04AtanPositive.hi = N3.frac (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_995e2417e9c34cfc
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1055394738180 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10062156771074064059272768557260806083444330844101703603169861752572414071811659852155880836213249683931085825300639358959717470302468527089182233443017502543018649228970819584 rfl
  have hInt13 : (14153358954565707925467137956997227834123915616900325893319938068749636922732012872575281775240447526171574937850664659454806372997297207080401514257565533900421240161943404609 : Int) * 1099511627776 < ((1055394738180 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4682831222194106994201644432099114297715533252299281741057624215016620614093196680315809294668785591955083243351954980901301661808472225919536119083326689456981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P04AtanPositive.lo) = N3.frac (1055394738180) 1099511627776 := root129_rdn_cert (1055394738180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1055394738182 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10062156985140350764543527982165656022017953355340057354540609874081074008832140701456289064640490283200961326979621474901500571939468676585354915865765038377612876039151681535 rfl
  have hInt17 : (14153358954579118414119412953416687957934651557615032311438631740949878188995321311425103950731012020382813713925230676150933905170822678373205019262510216628284760909425688511 : Int) * 1099511627776 ≤ (1055394738182 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4682831008127820288930885007194264359141910741060927989686876093507960677072715831015401066241544992685207741672972864959518560171472076423363436660579153622387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G026082P04AtanPositive.hi) = N3.frac (1055394738182) 1099511627776 := root129_rup_cert (1055394738182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P04AtanValue.lo = N3.frac (263848684545) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G026082P04AtanValue.hi = N3.frac (527697369091) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055394738180 : Int) * 274877906944 = (263848684545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P04AtanPositive.lo) = q11EdgeS004G026082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1055394738182 : Int) * 549755813888 = (527697369091 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P04AtanPositive.hi) = q11EdgeS004G026082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P04 : EV := ⟨⟨((25099124477 : Rat) / 274877906944), ((12549562239 : Rat) / 137438953472)⟩, ⟨((110598697609 : Rat) / 274877906944), ((442394790437 : Rat) / 1099511627776)⟩, ⟨((263848684545 : Rat) / 274877906944), ((527697369091 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G026082P04AtU_exact : edge q11EdgeS004G026082P04U q11EdgeS004G026082Y = q11EdgeS004G026082P04 := by
  refine q11Edge082_exact q11EdgeS004G026082P04U q11EdgeS004G026082Y q11EdgeS004G026082P04LogArgument q11EdgeS004G026082P04AtanArgument q11EdgeS004G026082P04LogValue q11EdgeS004G026082P04AtanValue q11EdgeS004G026082P04
    q11EdgeS004G026082P04LogArgument_exact q11EdgeS004G026082P04AtanArgument_exact q11EdgeS004G026082P04LogValue_exact q11EdgeS004G026082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P04U = N3.frac (7367988831396672610531) (6015342333485144845000) := rfl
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
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (7367988831396672610531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7367988831396672610531 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P04LogValue.lo = N3.frac (110598697609) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G026082P04LogValue.hi = N3.frac (442394790437) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (110598697609 : Int) * (274877906944 : Int) = (110598697609 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) = N3.frac (110598697609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (442394790437 : Int) * (1099511627776 : Int) = (442394790437 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) = N3.frac (442394790437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P04AtanValue.lo = N3.frac (263848684545) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G026082P04AtanValue.hi = N3.frac (527697369091) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((110598697609 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-164279209335 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) - (1 : Rat)) = N3.frac (-164279209335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (330696942036006691982054260736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7367988831396672610531 : Int) * (-164279209335 : Int) * (330696942036006691982054260736000 : Int) = (-242081475922191200041576614901377 : Int) * 6015342333485144845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) - (1 : Rat))) = N3.frac (-242081475922191200041576614901377) (330696942036006691982054260736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2583569859656302281109798912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (263848684545 : Int) * (2583569859656302281109798912 : Int) = (2127167508767385642619921875 : Int) * 1203068466697028969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.lo) = N3.frac (2127167508767385642619921875) (2583569859656302281109798912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (330696942036006691982054260736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2583569859656302281109798912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (330696942036006691982054260736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-242081475922191200041576614901377 : Int) * 2583569859656302281109798912 + (2127167508767385642619921875 : Int) * 330696942036006691982054260736000) * (330696942036006691982054260736000 : Int) = (30195965200034162213773385098623 : Int) * 330696942036006691982054260736000 * 2583569859656302281109798912 := rfl
  have hBridge57 : ((q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.lo)) = N3.frac (30195965200034162213773385098623) (330696942036006691982054260736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((442394790437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-657116837339 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) - (1 : Rat)) = N3.frac (-657116837339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7367988831396672610531 : Int) * (-657116837339 : Int) * (6613938840720133839641085214720000 : Int) = (-4841629518436456012000135625417009 : Int) * 6015342333485144845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4841629518436456012000135625417009) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (527697369091 : Int) * (5167139719312604562219597824 : Int) = (4254335017542833358819765625 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.hi) = N3.frac (4254335017542833358819765625) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4841629518436456012000135625417009 : Int) * 5167139719312604562219597824 + (4254335017542833358819765625 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (603919304018370687289164374582991 : Int) * 6613938840720133839641085214720000 * 5167139719312604562219597824 := rfl
  have hBridge77 : ((q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.hi)) = N3.frac (603919304018370687289164374582991) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (330696942036006691982054260736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (100396497908 : Int) * 330696942036006691982054260736000 ≤ (30195965200034162213773385098623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57068034224095375448366485864448 rfl
  have hInt80 : (30195965200034162213773385098623 : Int) * 1099511627776 < ((100396497908 : Int)+1) * 330696942036006691982054260736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273628907811911316533687774871551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.lo))) = N3.frac (100396497908) 1099511627776 := root129_rdn_cert (100396497908 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((100396497912 : Int)-1) * 6613938840720133839641085214720000 < (603919304018370687289164374582991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747093421506373555163969162838015 rfl
  have hInt84 : (603919304018370687289164374582991 : Int) * 1099511627776 ≤ (100396497912 : Int) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5866845419213760284477116051881984 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.hi))) = N3.frac (100396497912) 1099511627776 := root129_rup_cert (100396497912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P04.g.lo = N3.frac (25099124477) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (100396497908 : Int) * 274877906944 = (25099124477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.lo))) = q11EdgeS004G026082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P04.g.hi = N3.frac (12549562239) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (100396497912 : Int) * 137438953472 = (12549562239 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P04AtanValue.hi))) = q11EdgeS004G026082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P04.l.lo = N3.frac (110598697609) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (110598697609 : Int) * 274877906944 = (110598697609 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.lo) = q11EdgeS004G026082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P04.l.hi = N3.frac (442394790437) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (442394790437 : Int) * 1099511627776 = (442394790437 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P04LogValue.hi) = q11EdgeS004G026082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P04.a.lo = N3.frac (263848684545) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (263848684545 : Int) * 274877906944 = (263848684545 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G026082P04AtanValue.lo = q11EdgeS004G026082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P04.a.hi = N3.frac (527697369091) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (527697369091 : Int) * 549755813888 = (527697369091 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G026082P04AtanValue.hi = q11EdgeS004G026082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P04_exact : edge (q11EdgeS004G026082X - pinnedEdge 4) q11EdgeS004G026082Y = q11EdgeS004G026082P04 := by
  rw [q11EdgeS004G026082P04U_exact]
  exact q11EdgeS004G026082P04AtU_exact

end Li2Lean.P0.Q11Data
end
