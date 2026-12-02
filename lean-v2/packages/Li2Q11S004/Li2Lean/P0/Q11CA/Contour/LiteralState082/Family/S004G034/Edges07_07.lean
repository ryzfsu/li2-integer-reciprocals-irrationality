/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082P07U : Rat := ((21508367290295618083 : Rat) / 33254887633080600625)
def q11EdgeS004G034082P07LogArgument : Rat := ((1544846269410207912152609300190996594889 : Rat) / 1105887551488817072144055637710750390625)
def q11EdgeS004G034082P07AtanArgument : Rat := ((21508367290295618083 : Rat) / 32897361686250000000)
theorem q11EdgeS004G034082P07U_exact : q11EdgeS004G034082X - pinnedEdge 7 = q11EdgeS004G034082P07U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (36 : Int) * 266039101064644805000) * (33254887633080600625 : Int) = (21508367290295618083 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 7) = N3.frac (21508367290295618083) (33254887633080600625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P07U = N3.frac (21508367290295618083) (33254887633080600625) := rfl
  have hInt9 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21508367290295618083 : Int) * 33254887633080600625 = (21508367290295618083 : Int) * 33254887633080600625 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 7) = q11EdgeS004G034082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P07LogArgument_exact : q11EdgeS004G034082P07U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P07LogArgument := by
  have hBridge1 : q11EdgeS004G034082P07U = N3.frac (21508367290295618083) (33254887633080600625) := rfl
  have hInt2 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21508367290295618083 : Int) * (21508367290295618083 : Int) * (1105887551488817072144055637710750390625 : Int) = (462609863494258468713546800190996594889 : Int) * 33254887633080600625 * 33254887633080600625 := rfl
  have hBridge6 : (q11EdgeS004G034082P07U * q11EdgeS004G034082P07U) = N3.frac (462609863494258468713546800190996594889) (1105887551488817072144055637710750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07U ^ 2) = (q11EdgeS004G034082P07U * q11EdgeS004G034082P07U) := pow_two q11EdgeS004G034082P07U
  have hBridge8 : (q11EdgeS004G034082P07U ^ 2) = N3.frac (462609863494258468713546800190996594889) (1105887551488817072144055637710750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((462609863494258468713546800190996594889 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 1105887551488817072144055637710750390625) * (1105887551488817072144055637710750390625 : Int) = (1544846269410207912152609300190996594889 : Int) * 1105887551488817072144055637710750390625 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P07U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (1544846269410207912152609300190996594889) (1105887551488817072144055637710750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P07LogArgument = N3.frac (1544846269410207912152609300190996594889) (1105887551488817072144055637710750390625) := rfl
  have hInt23 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1544846269410207912152609300190996594889 : Int) * 1105887551488817072144055637710750390625 = (1544846269410207912152609300190996594889 : Int) * 1105887551488817072144055637710750390625 := rfl
  have hBridge26 : ((q11EdgeS004G034082P07U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P07AtanArgument_exact : q11EdgeS004G034082P07U / q11EdgeS004G034082Y = q11EdgeS004G034082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P07U = N3.frac (21508367290295618083) (33254887633080600625) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21508367290295618083 : Int) * 53207820212928961 * (32897361686250000000 : Int) = (21508367290295618083 : Int) * 33254887633080600625 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P07U / q11EdgeS004G034082Y) = N3.frac (21508367290295618083) (32897361686250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P07AtanArgument = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hInt10 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21508367290295618083 : Int) * 32897361686250000000 = (21508367290295618083 : Int) * 32897361686250000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P07U / q11EdgeS004G034082Y) = q11EdgeS004G034082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P07LogK : Int := 1
def q11EdgeS004G034082P07LogDown : Rat := ((749970487 : Rat) / 1073741824)
def q11EdgeS004G034082P07LogUp : Rat := ((767969778689 : Rat) / 1099511627776)
def q11EdgeS004G034082P07LogY : Rat := ((-323771337 : Rat) / 1823712311)
theorem q11EdgeS004G034082P07LogK_exact : logRed q11EdgeS004G034082P07LogArgument = q11EdgeS004G034082P07LogK := by
  have hBridge1 : q11EdgeS004G034082P07LogArgument = N3.frac (1544846269410207912152609300190996594889) (1105887551488817072144055637710750390625) := rfl
  have hInt2 : (1105887551488817072144055637710750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-268247942862454505880576082412006748491 : Int) * 1544846269410207912152609300190996594889 + (374723300981307732727021032036629613156 : Int) * 1105887551488817072144055637710750390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P07LogArgument.num = (1544846269410207912152609300190996594889 : Int) ∧ q11EdgeS004G034082P07LogArgument.den = (1105887551488817072144055637710750390625 : Nat) := N3.canonical hInt2 (-268247942862454505880576082412006748491) (374723300981307732727021032036629613156) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1544846269410207912152609300190996594889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1544846269410207912152609300190996594889 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1544846269410207912152609300190996594889 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 1105887551488817072144055637710750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1105887551488817072144055637710750390625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1105887551488817072144055637710750390625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2211775102977634144288111275421500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1544846269410207912152609300190996594889 : Int) * 1 * (2211775102977634144288111275421500781250 : Int) = (1544846269410207912152609300190996594889 : Int) * 1105887551488817072144055637710750390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P07LogArgument / pow2z (1 : Int)) = N3.frac (1544846269410207912152609300190996594889) (2211775102977634144288111275421500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2211775102977634144288111275421500781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2211775102977634144288111275421500781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1544846269410207912152609300190996594889 : Int) * 3 ≤ (4 : Int) * 2211775102977634144288111275421500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4212561603679912840694617201113013340333 rfl
  have hBridge42 : (q11EdgeS004G034082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2211775102977634144288111275421500781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2211775102977634144288111275421500781249 rfl
  have hInt45 : (2 : Int) * 2211775102977634144288111275421500781250 ≤ (1544846269410207912152609300190996594889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210988602275355447881605349729988222167 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 129 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1544846269410207912152609300190996594889 : Int) - (Nat.log2 1105887551488817072144055637710750390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G034082P07LogDown_exact : rdn (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK) = q11EdgeS004G034082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogArgument = N3.frac (1544846269410207912152609300190996594889) (1105887551488817072144055637710750390625) := rfl
  have hInt10 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2211775102977634144288111275421500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1544846269410207912152609300190996594889 : Int) * 1 * (2211775102977634144288111275421500781250 : Int) = (1544846269410207912152609300190996594889 : Int) * 1105887551488817072144055637710750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK) = N3.frac (1544846269410207912152609300190996594889) (2211775102977634144288111275421500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2211775102977634144288111275421500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (767969778688 : Int) * 2211775102977634144288111275421500781250 ≤ (1544846269410207912152609300190996594889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1536633358736788283791524852696032036864 rfl
  have hInt18 : (1544846269410207912152609300190996594889 : Int) * 1099511627776 < ((767969778688 : Int)+1) * 2211775102977634144288111275421500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675141744240845860496586422725468744385 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK)) = N3.frac (767969778688) 1099511627776 := root129_rdn_cert (767969778688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P07LogDown = N3.frac (749970487) (1073741824) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (767969778688 : Int) * 1073741824 = (749970487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK)) = q11EdgeS004G034082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P07LogUp_exact : rup (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK) = q11EdgeS004G034082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogArgument = N3.frac (1544846269410207912152609300190996594889) (1105887551488817072144055637710750390625) := rfl
  have hInt10 : (1105887551488817072144055637710750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2211775102977634144288111275421500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1544846269410207912152609300190996594889 : Int) * 1 * (2211775102977634144288111275421500781250 : Int) = (1544846269410207912152609300190996594889 : Int) * 1105887551488817072144055637710750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK) = N3.frac (1544846269410207912152609300190996594889) (2211775102977634144288111275421500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2211775102977634144288111275421500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((767969778689 : Int)-1) * 2211775102977634144288111275421500781250 < (1544846269410207912152609300190996594889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536633358736788283791524852696032036863 rfl
  have hInt18 : (1544846269410207912152609300190996594889 : Int) * 1099511627776 ≤ (767969778689 : Int) * 2211775102977634144288111275421500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675141744240845860496586422725468744386 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK)) = N3.frac (767969778689) 1099511627776 := root129_rup_cert (767969778689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P07LogUp = N3.frac (767969778689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (767969778689 : Int) * 1099511627776 = (767969778689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P07LogArgument / pow2z q11EdgeS004G034082P07LogK)) = q11EdgeS004G034082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P07LogY_exact : logCoordinate q11EdgeS004G034082P07LogDown = q11EdgeS004G034082P07LogY := by
  have hBridge1 : q11EdgeS004G034082P07LogDown = N3.frac (749970487) (1073741824) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749970487 : Int) * 1 - (1 : Int) * 1073741824) * (1073741824 : Int) = (-323771337 : Int) * 1073741824 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P07LogDown - (1 : Rat)) = N3.frac (-323771337) (1073741824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749970487 : Int) * 1 + (1 : Int) * 1073741824) * (1073741824 : Int) = (1823712311 : Int) * 1073741824 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P07LogDown + (1 : Rat)) = N3.frac (1823712311) (1073741824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-323771337 : Int) * 1073741824 * (1823712311 : Int) = (-323771337 : Int) * 1073741824 * (1823712311 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P07LogDown - (1 : Rat)) / (q11EdgeS004G034082P07LogDown + (1 : Rat))) = N3.frac (-323771337) (1823712311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P07LogDown = ((q11EdgeS004G034082P07LogDown - (1 : Rat)) / (q11EdgeS004G034082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P07LogDown = N3.frac (-323771337) (1823712311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt23 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-323771337 : Int) * 1823712311 = (-323771337 : Int) * 1823712311 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P07LogDown = q11EdgeS004G034082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P07LogH0 : Rat := ((158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532 : Rat) / 156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385)
def q11EdgeS004G034082P07LogH1 : Rat := ((48021268371736767116740354255718884395909755739643988867521918041078928440289 : Rat) / 141329435024980494995097748211025235303661934846920897722531812430129585599555)
def q11EdgeS004G034082P07LogH2 : Rat := ((2898264305164579793303001479886065065227872037901703384672 : Rat) / 14164417149192288403319884103466906070096140236842660863985)
def q11EdgeS004G034082P07LogH3 : Rat := ((124739479917271058989774370495493716375 : Rat) / 851757653205945590292075047933760667757)
def q11EdgeS004G034082P07LogH4 : Rat := ((37528643434187476052 : Rat) / 329266732736003111379)
def q11EdgeS004G034082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P07LogP1 : Rat := ((104827878662767569 : Rat) / 3325926593292960721)
def q11EdgeS004G034082P07LogP2 : Rat := ((10988884144935920170238014518169761 : Rat) / 11061787703973319354442533090048839841)
def q11EdgeS004G034082P07LogP3 : Rat := ((1151941413784552988185273288879643522991236827281009 : Rat) / 36790693894005943904726971697316639143106857758032885361)
def q11EdgeS004G034082P07LogP4 : Rat := ((120755574750824049374432543454573327183011640518818323489209214797121 : Rat) / 122363147207775320342075972477078125804036307226771340019508062710068905281)
def q11EdgeS004G034082P07LogP5 : Rat := ((12658550737832142568090426935114338863869253914212787004250476896827183962724713368849 : Rat) / 406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601)
def q11EdgeS004G034082P07LogP6 : Rat := ((1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081 : Rat) / 1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321)
theorem q11EdgeS004G034082P07LogH6_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 6 0 = q11EdgeS004G034082P07LogH6 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P07LogH5_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 5 1 = q11EdgeS004G034082P07LogH5 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104827878662767569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3325926593292960721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH6)) = q11EdgeS004G034082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 5 0 q11EdgeS004G034082P07LogH6 q11EdgeS004G034082P07LogH5 q11EdgeS004G034082P07LogH6_exact hBridge32
theorem q11EdgeS004G034082P07LogH4_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 4 2 = q11EdgeS004G034082P07LogH4 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH4 = N3.frac (37528643434187476052) (329266732736003111379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36585192526222567931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104827878662767569 : Int) * (1 : Int) * (36585192526222567931 : Int) = (104827878662767569 : Int) * 3325926593292960721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH5) = N3.frac (104827878662767569) (36585192526222567931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36585192526222567931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329266732736003111379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36585192526222567931 + (104827878662767569 : Int) * 9) * (329266732736003111379 : Int) = (37528643434187476052 : Int) * 9 * 36585192526222567931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH5)) = N3.frac (37528643434187476052) (329266732736003111379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329266732736003111379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329266732736003111379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37528643434187476052 : Int) * 329266732736003111379 = (37528643434187476052 : Int) * 329266732736003111379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH5)) = q11EdgeS004G034082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 4 1 q11EdgeS004G034082P07LogH5 q11EdgeS004G034082P07LogH4 q11EdgeS004G034082P07LogH5_exact hBridge32
theorem q11EdgeS004G034082P07LogH3_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 3 3 = q11EdgeS004G034082P07LogH3 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH3 = N3.frac (124739479917271058989774370495493716375) (851757653205945590292075047933760667757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P07LogH4 = N3.frac (37528643434187476052) (329266732736003111379) := rfl
  have hInt19 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329266732736003111379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121679664743706512898867863990537238251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104827878662767569 : Int) * (37528643434187476052 : Int) * (121679664743706512898867863990537238251 : Int) = (437116453366363727272358072136639732 : Int) * 3325926593292960721 * 329266732736003111379 := rfl
  have hBridge23 : ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH4) = N3.frac (437116453366363727272358072136639732) (121679664743706512898867863990537238251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121679664743706512898867863990537238251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (851757653205945590292075047933760667757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121679664743706512898867863990537238251 + (437116453366363727272358072136639732 : Int) * 7) * (851757653205945590292075047933760667757 : Int) = (124739479917271058989774370495493716375 : Int) * 7 * 121679664743706512898867863990537238251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH4)) = N3.frac (124739479917271058989774370495493716375) (851757653205945590292075047933760667757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (851757653205945590292075047933760667757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (851757653205945590292075047933760667757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124739479917271058989774370495493716375 : Int) * 851757653205945590292075047933760667757 = (124739479917271058989774370495493716375 : Int) * 851757653205945590292075047933760667757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH4)) = q11EdgeS004G034082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 3 2 q11EdgeS004G034082P07LogH4 q11EdgeS004G034082P07LogH3 q11EdgeS004G034082P07LogH4_exact hBridge32
theorem q11EdgeS004G034082P07LogH2_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 2 4 = q11EdgeS004G034082P07LogH2 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH2 = N3.frac (2898264305164579793303001479886065065227872037901703384672) (14164417149192288403319884103466906070096140236842660863985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P07LogH3 = N3.frac (124739479917271058989774370495493716375) (851757653205945590292075047933760667757) := rfl
  have hInt19 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (851757653205945590292075047933760667757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2832883429838457680663976820693381214019228047368532172797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104827878662767569 : Int) * (124739479917271058989774370495493716375 : Int) * (2832883429838457680663976820693381214019228047368532172797 : Int) = (13076175065224422527804931838536770241728798106634242375 : Int) * 3325926593292960721 * 851757653205945590292075047933760667757 := rfl
  have hBridge23 : ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH3) = N3.frac (13076175065224422527804931838536770241728798106634242375) (2832883429838457680663976820693381214019228047368532172797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2832883429838457680663976820693381214019228047368532172797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14164417149192288403319884103466906070096140236842660863985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2832883429838457680663976820693381214019228047368532172797 + (13076175065224422527804931838536770241728798106634242375 : Int) * 5) * (14164417149192288403319884103466906070096140236842660863985 : Int) = (2898264305164579793303001479886065065227872037901703384672 : Int) * 5 * 2832883429838457680663976820693381214019228047368532172797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH3)) = N3.frac (2898264305164579793303001479886065065227872037901703384672) (14164417149192288403319884103466906070096140236842660863985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14164417149192288403319884103466906070096140236842660863985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14164417149192288403319884103466906070096140236842660863985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2898264305164579793303001479886065065227872037901703384672 : Int) * 14164417149192288403319884103466906070096140236842660863985 = (2898264305164579793303001479886065065227872037901703384672 : Int) * 14164417149192288403319884103466906070096140236842660863985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH3)) = q11EdgeS004G034082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 2 3 q11EdgeS004G034082P07LogH3 q11EdgeS004G034082P07LogH2 q11EdgeS004G034082P07LogH3_exact hBridge32
theorem q11EdgeS004G034082P07LogH1_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 1 5 = q11EdgeS004G034082P07LogH1 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH1 = N3.frac (48021268371736767116740354255718884395909755739643988867521918041078928440289) (141329435024980494995097748211025235303661934846920897722531812430129585599555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P07LogH2 = N3.frac (2898264305164579793303001479886065065227872037901703384672) (14164417149192288403319884103466906070096140236842660863985) := rfl
  have hInt19 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14164417149192288403319884103466906070096140236842660863985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47109811674993498331699249403675078434553978282306965907510604143376528533185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104827878662767569 : Int) * (2898264305164579793303001479886065065227872037901703384672 : Int) * (47109811674993498331699249403675078434553978282306965907510604143376528533185 : Int) = (303818898914422928347034950681268653785259152445674320003771299234133302368 : Int) * 3325926593292960721 * 14164417149192288403319884103466906070096140236842660863985 := rfl
  have hBridge23 : ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH2) = N3.frac (303818898914422928347034950681268653785259152445674320003771299234133302368) (47109811674993498331699249403675078434553978282306965907510604143376528533185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47109811674993498331699249403675078434553978282306965907510604143376528533185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141329435024980494995097748211025235303661934846920897722531812430129585599555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47109811674993498331699249403675078434553978282306965907510604143376528533185 + (303818898914422928347034950681268653785259152445674320003771299234133302368 : Int) * 3) * (141329435024980494995097748211025235303661934846920897722531812430129585599555 : Int) = (48021268371736767116740354255718884395909755739643988867521918041078928440289 : Int) * 3 * 47109811674993498331699249403675078434553978282306965907510604143376528533185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH2)) = N3.frac (48021268371736767116740354255718884395909755739643988867521918041078928440289) (141329435024980494995097748211025235303661934846920897722531812430129585599555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141329435024980494995097748211025235303661934846920897722531812430129585599555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141329435024980494995097748211025235303661934846920897722531812430129585599555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48021268371736767116740354255718884395909755739643988867521918041078928440289 : Int) * 141329435024980494995097748211025235303661934846920897722531812430129585599555 = (48021268371736767116740354255718884395909755739643988867521918041078928440289 : Int) * 141329435024980494995097748211025235303661934846920897722531812430129585599555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH2)) = q11EdgeS004G034082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 1 4 q11EdgeS004G034082P07LogH2 q11EdgeS004G034082P07LogH1 q11EdgeS004G034082P07LogH2_exact hBridge32
theorem q11EdgeS004G034082P07LogH0_exact : hsum (q11EdgeS004G034082P07LogY ^ 2) 0 6 = q11EdgeS004G034082P07LogH0 := by
  have hBridge1 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt2 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge6 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge8 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P07LogH0 = N3.frac (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532) (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P07LogH1 = N3.frac (48021268371736767116740354255718884395909755739643988867521918041078928440289) (141329435024980494995097748211025235303661934846920897722531812430129585599555) := rfl
  have hInt19 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141329435024980494995097748211025235303661934846920897722531812430129585599555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104827878662767569 : Int) * (48021268371736767116740354255718884395909755739643988867521918041078928440289 : Int) * (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) = (1677989231368206590153545021158807936670713644051447394461863071308928524404156372079100729147 : Int) * 3325926593292960721 * 141329435024980494995097748211025235303661934846920897722531812430129585599555 := rfl
  have hBridge23 : ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH1) = N3.frac (1677989231368206590153545021158807936670713644051447394461863071308928524404156372079100729147) (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 + (1677989231368206590153545021158807936670713644051447394461863071308928524404156372079100729147 : Int) * 1) * (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) = (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532 : Int) * 1 * 156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH1)) = N3.frac (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532) (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532 : Int) * 156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 = (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532 : Int) * 156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P07LogY ^ 2) * q11EdgeS004G034082P07LogH1)) = q11EdgeS004G034082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 0 5 q11EdgeS004G034082P07LogH1 q11EdgeS004G034082P07LogH0 q11EdgeS004G034082P07LogH1_exact hBridge32
theorem q11EdgeS004G034082P07LogP0_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P07LogP0 := by
  have hBridge1 : q11EdgeS004G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P07LogP1_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P07LogP1 := by
  have hBridge1 : q11EdgeS004G034082P07LogP1 = N3.frac (104827878662767569) (3325926593292960721) := rfl
  have hBridge2 : q11EdgeS004G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt4 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge8 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge10 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104827878662767569 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1 * 3325926593292960721 := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogP0 * (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104827878662767569 : Int) * 3325926593292960721 = (104827878662767569 : Int) * 3325926593292960721 := rfl
  have hBridge19 : (q11EdgeS004G034082P07LogP0 * (q11EdgeS004G034082P07LogY ^ 2)) = q11EdgeS004G034082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 0 q11EdgeS004G034082P07LogP0 q11EdgeS004G034082P07LogP1 q11EdgeS004G034082P07LogP0_exact hBridge19
theorem q11EdgeS004G034082P07LogP2_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P07LogP2 := by
  have hBridge1 : q11EdgeS004G034082P07LogP2 = N3.frac (10988884144935920170238014518169761) (11061787703973319354442533090048839841) := rfl
  have hBridge2 : q11EdgeS004G034082P07LogP1 = N3.frac (104827878662767569) (3325926593292960721) := rfl
  have hBridge3 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt4 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge8 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge10 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge9.trans hBridge8
  have hInt11 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11061787703973319354442533090048839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104827878662767569 : Int) * (104827878662767569 : Int) * (11061787703973319354442533090048839841 : Int) = (10988884144935920170238014518169761 : Int) * 3325926593292960721 * 3325926593292960721 := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogP1 * (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (10988884144935920170238014518169761) (11061787703973319354442533090048839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11061787703973319354442533090048839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11061787703973319354442533090048839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10988884144935920170238014518169761 : Int) * 11061787703973319354442533090048839841 = (10988884144935920170238014518169761 : Int) * 11061787703973319354442533090048839841 := rfl
  have hBridge19 : (q11EdgeS004G034082P07LogP1 * (q11EdgeS004G034082P07LogY ^ 2)) = q11EdgeS004G034082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 1 q11EdgeS004G034082P07LogP1 q11EdgeS004G034082P07LogP2 q11EdgeS004G034082P07LogP1_exact hBridge19
theorem q11EdgeS004G034082P07LogP3_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P07LogP3 := by
  have hBridge1 : q11EdgeS004G034082P07LogP3 = N3.frac (1151941413784552988185273288879643522991236827281009) (36790693894005943904726971697316639143106857758032885361) := rfl
  have hBridge2 : q11EdgeS004G034082P07LogP2 = N3.frac (10988884144935920170238014518169761) (11061787703973319354442533090048839841) := rfl
  have hBridge3 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt4 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge8 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge10 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge9.trans hBridge8
  have hInt11 : (11061787703973319354442533090048839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36790693894005943904726971697316639143106857758032885361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10988884144935920170238014518169761 : Int) * (104827878662767569 : Int) * (36790693894005943904726971697316639143106857758032885361 : Int) = (1151941413784552988185273288879643522991236827281009 : Int) * 11061787703973319354442533090048839841 * 3325926593292960721 := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogP2 * (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (1151941413784552988185273288879643522991236827281009) (36790693894005943904726971697316639143106857758032885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36790693894005943904726971697316639143106857758032885361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36790693894005943904726971697316639143106857758032885361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151941413784552988185273288879643522991236827281009 : Int) * 36790693894005943904726971697316639143106857758032885361 = (1151941413784552988185273288879643522991236827281009 : Int) * 36790693894005943904726971697316639143106857758032885361 := rfl
  have hBridge19 : (q11EdgeS004G034082P07LogP2 * (q11EdgeS004G034082P07LogY ^ 2)) = q11EdgeS004G034082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 2 q11EdgeS004G034082P07LogP2 q11EdgeS004G034082P07LogP3 q11EdgeS004G034082P07LogP2_exact hBridge19
theorem q11EdgeS004G034082P07LogP4_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P07LogP4 := by
  have hBridge1 : q11EdgeS004G034082P07LogP4 = N3.frac (120755574750824049374432543454573327183011640518818323489209214797121) (122363147207775320342075972477078125804036307226771340019508062710068905281) := rfl
  have hBridge2 : q11EdgeS004G034082P07LogP3 = N3.frac (1151941413784552988185273288879643522991236827281009) (36790693894005943904726971697316639143106857758032885361) := rfl
  have hBridge3 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt4 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge8 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge10 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge9.trans hBridge8
  have hInt11 : (36790693894005943904726971697316639143106857758032885361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122363147207775320342075972477078125804036307226771340019508062710068905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1151941413784552988185273288879643522991236827281009 : Int) * (104827878662767569 : Int) * (122363147207775320342075972477078125804036307226771340019508062710068905281 : Int) = (120755574750824049374432543454573327183011640518818323489209214797121 : Int) * 36790693894005943904726971697316639143106857758032885361 * 3325926593292960721 := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogP3 * (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (120755574750824049374432543454573327183011640518818323489209214797121) (122363147207775320342075972477078125804036307226771340019508062710068905281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122363147207775320342075972477078125804036307226771340019508062710068905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122363147207775320342075972477078125804036307226771340019508062710068905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120755574750824049374432543454573327183011640518818323489209214797121 : Int) * 122363147207775320342075972477078125804036307226771340019508062710068905281 = (120755574750824049374432543454573327183011640518818323489209214797121 : Int) * 122363147207775320342075972477078125804036307226771340019508062710068905281 := rfl
  have hBridge19 : (q11EdgeS004G034082P07LogP3 * (q11EdgeS004G034082P07LogY ^ 2)) = q11EdgeS004G034082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 3 q11EdgeS004G034082P07LogP3 q11EdgeS004G034082P07LogP4 q11EdgeS004G034082P07LogP3_exact hBridge19
theorem q11EdgeS004G034082P07LogP5_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P07LogP5 := by
  have hBridge1 : q11EdgeS004G034082P07LogP5 = N3.frac (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849) (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601) := rfl
  have hBridge2 : q11EdgeS004G034082P07LogP4 = N3.frac (120755574750824049374432543454573327183011640518818323489209214797121) (122363147207775320342075972477078125804036307226771340019508062710068905281) := rfl
  have hBridge3 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt4 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge8 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge10 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge9.trans hBridge8
  have hInt11 : (122363147207775320342075972477078125804036307226771340019508062710068905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120755574750824049374432543454573327183011640518818323489209214797121 : Int) * (104827878662767569 : Int) * (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 : Int) = (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849 : Int) * 122363147207775320342075972477078125804036307226771340019508062710068905281 * 3325926593292960721 := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogP4 * (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849) (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849 : Int) * 406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 = (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849 : Int) * 406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 := rfl
  have hBridge19 : (q11EdgeS004G034082P07LogP4 * (q11EdgeS004G034082P07LogY ^ 2)) = q11EdgeS004G034082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 4 q11EdgeS004G034082P07LogP4 q11EdgeS004G034082P07LogP5 q11EdgeS004G034082P07LogP4_exact hBridge19
theorem q11EdgeS004G034082P07LogP6_exact : (q11EdgeS004G034082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P07LogP6 := by
  have hBridge1 : q11EdgeS004G034082P07LogP6 = N3.frac (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081) (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321) := rfl
  have hBridge2 : q11EdgeS004G034082P07LogP5 = N3.frac (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849) (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601) := rfl
  have hBridge3 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hInt4 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge8 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge10 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge9.trans hBridge8
  have hInt11 : (406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12658550737832142568090426935114338863869253914212787004250476896827183962724713368849 : Int) * (104827878662767569 : Int) * (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 : Int) = (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081 : Int) * 406970845337361230124623328341270765083904824651916062576459446819581057053331038083802467601 * 3325926593292960721 := rfl
  have hBridge15 : (q11EdgeS004G034082P07LogP5 * (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081) (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081 : Int) * 1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 = (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081 : Int) * 1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 := rfl
  have hBridge19 : (q11EdgeS004G034082P07LogP5 * (q11EdgeS004G034082P07LogY ^ 2)) = q11EdgeS004G034082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07LogY ^ 2) 5 q11EdgeS004G034082P07LogP5 q11EdgeS004G034082P07LogP6 q11EdgeS004G034082P07LogP5_exact hBridge19
def q11EdgeS004G034082P07LogPositive : QI := ⟨((367540542931 : Rat) / 1099511627776), ((91885135931 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082P07LogPositive_exact : logPos q11EdgeS004G034082P07LogArgument q11EdgeS004G034082P07LogK = q11EdgeS004G034082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P07LogArgument q11EdgeS004G034082P07LogK q11EdgeS004G034082P07LogDown q11EdgeS004G034082P07LogUp q11EdgeS004G034082P07LogY q11EdgeS004G034082P07LogH0 q11EdgeS004G034082P07LogP6 q11EdgeS004G034082P07LogPositive
    q11EdgeS004G034082P07LogDown_exact q11EdgeS004G034082P07LogUp_exact q11EdgeS004G034082P07LogY_exact q11EdgeS004G034082P07LogH0_exact q11EdgeS004G034082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P07LogDown = N3.frac (749970487) (1073741824) := rfl
  have hBridge5 : q11EdgeS004G034082P07LogUp = N3.frac (767969778689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082P07LogY = N3.frac (-323771337) (1823712311) := rfl
  have hBridge7 : q11EdgeS004G034082P07LogH0 = N3.frac (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532) (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385) := rfl
  have hBridge8 : q11EdgeS004G034082P07LogP6 = N3.frac (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081) (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1073741824 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073741823 rfl
  have hInt11 : (0 : Int) * 1073741824 < (749970487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749970486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1823712311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1823712310 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-323771337 : Int) * 1 < (0 : Int) * 1823712311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323771336 rfl
  have hBridge16 : q11EdgeS004G034082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082P07LogY) = N3.frac (323771337) (1823712311) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-323771337) (1823712311))
  have hInt18 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-323771337 : Int) * (158361764686252280188133526432548052493974071135039131486398750096847635489936606034343050755532 : Int) * (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) = (-51273000282147286275810603387590923272720169454724727148670120633985238427865424980981517459777455786284 : Int) * 1823712311 * 156683775454884073597979981411389244557303357490987684091936887025538706965532449662263950026385 := rfl
  have hBridge22 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0) = N3.frac (-51273000282147286275810603387590923272720169454724727148670120633985238427865424980981517459777455786284) (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-51273000282147286275810603387590923272720169454724727148670120633985238427865424980981517459777455786284 : Int) * (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) = (-102546000564294572551621206775181846545440338909449454297340241267970476855730849961963034919554911572568 : Int) * 1 * 285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) = N3.frac (-102546000564294572551621206775181846545440338909449454297340241267970476855730849961963034919554911572568) (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2468495203807641534488826456833012519497193143410921732744977226959090333079205222499458324123012897576058887015690751831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323771337 : Int) * (1326969020791954725182555427636789062430195863118967852688097865104299867528879328705516868115852058081 : Int) * (2468495203807641534488826456833012519497193143410921732744977226959090333079205222499458324123012897576058887015690751831 : Int) = (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * 1823712311 * 1353555157202446243994690266053159587130293349986011983852302473687194587940249542187500385921896042722968100321 := rfl
  have hBridge32 : ((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) = N3.frac (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297) (2468495203807641534488826456833012519497193143410921732744977226959090333079205222499458324123012897576058887015690751831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1823712311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-323771337 : Int) * (-323771337 : Int) * (3325926593292960721 : Int) = (104827878662767569 : Int) * 1823712311 * 1823712311 := rfl
  have hBridge37 : (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) = N3.frac (104827878662767569) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082P07LogY ^ 2) = (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogY) := pow_two q11EdgeS004G034082P07LogY
  have hBridge39 : (q11EdgeS004G034082P07LogY ^ 2) = N3.frac (104827878662767569) (3325926593292960721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3325926593292960721 - (104827878662767569 : Int) * 1) * (3325926593292960721 : Int) = (3221098714630193152 : Int) * 1 * 3325926593292960721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2)) = N3.frac (3221098714630193152) (3325926593292960721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2468495203807641534488826456833012519497193143410921732744977226959090333079205222499458324123012897576058887015690751831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3325926593292960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2390692189085007840970094838289286040669776506134115426327000493635696537134594102430585218890492476837799719819355881472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3221098714630193152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * 3325926593292960721 * (2390692189085007840970094838289286040669776506134115426327000493635696537134594102430585218890492476837799719819355881472 : Int) = (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * 2468495203807641534488826456833012519497193143410921732744977226959090333079205222499458324123012897576058887015690751831 * (3221098714630193152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))) = N3.frac (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297) (2390692189085007840970094838289286040669776506134115426327000493635696537134594102430585218890492476837799719819355881472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2390692189085007840970094838289286040669776506134115426327000493635696537134594102430585218890492476837799719819355881472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * (1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 : Int) = (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * 1 * 2390692189085007840970094838289286040669776506134115426327000493635696537134594102430585218890492476837799719819355881472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2)))) = N3.frac (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297) (1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G034082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G034082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((767969778689 : Int) * 1073741824 - (749970487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 1073741824 := rfl
  have hBridge71 : (q11EdgeS004G034082P07LogUp - q11EdgeS004G034082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (767969778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749970487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1073741824 * (767969778688 : Int) = (1 : Int) * 1099511627776 * (749970487 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082P07LogUp - q11EdgeS004G034082P07LogDown) / q11EdgeS004G034082P07LogDown) = N3.frac (1) (767969778688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-102546000564294572551621206775181846545440338909449454297340241267970476855730849961963034919554911572568 : Int) * 1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 - (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * 285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735) * (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) = (-23593627924209635748481797704117807838638405658764565399739962284654320098231864390392730499885906747498777805546208097359 : Int) * 285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 * 1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) = N3.frac (-23593627924209635748481797704117807838638405658764565399739962284654320098231864390392730499885906747498777805546208097359) (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23593627924209635748481797704117807838638405658764565399739962284654320098231864390392730499885906747498777805546208097359 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480) * (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 : Int) = (2095858069724242918785761660737986007035132636668649223640013648562261995028931011251167051879814275541650133171519507049421796541513441 : Int) * 65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogK : Rat) * L2.lo)) = N3.frac (2095858069724242918785761660737986007035132636668649223640013648562261995028931011251167051879814275541650133171519507049421796541513441) (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-102546000564294572551621206775181846545440338909449454297340241267970476855730849961963034919554911572568 : Int) * 1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 + (429634534019391980215823539882569945130000983773897211724844489771664812558748146366647675665922091739087024297 : Int) * 285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735) * (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) = (-23593627876949837006348679880377218451555711694464457184611268994921426223348735008930434399554662424247347714246635424689 : Int) * 285746130231031710098466156831501720912143878017948311027844156703491111300062981119058557794607099325735 * 1195346094542503920485047419144643020334888253067057713163500246817848268567297051215292609445246238418899859909677940736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) = N3.frac (-23593627876949837006348679880377218451555711694464457184611268994921426223348735008930434399554662424247347714246635424689) (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (767969778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23593627876949837006348679880377218451555711694464457184611268994921426223348735008930434399554662424247347714246635424689 : Int) * 767969778688 + (1 : Int) * 65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480) * (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) = (-23593627876864229425133498649963444380451212052033836562029398089725902590646015038781127302271834439590765447451612023729 : Int) * 65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 * 767969778688 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogUp - q11EdgeS004G034082P07LogDown) / q11EdgeS004G034082P07LogDown)) = N3.frac (-23593627876864229425133498649963444380451212052033836562029398089725902590646015038781127302271834439590765447451612023729) (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23593627876864229425133498649963444380451212052033836562029398089725902590646015038781127302271834439590765447451612023729 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480) * (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 : Int) = (2095858074239452719831565025430120976156481133561929653845261818351300241356316137859689929800467966425749468995921802805098017654244639 : Int) * 65744035199837715626677608052955366118418853918688174223992513574981654771201337816841093519488543113039492295032286740480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogUp - q11EdgeS004G034082P07LogDown) / q11EdgeS004G034082P07LogDown)) + ((q11EdgeS004G034082P07LogK : Rat) * L2.hi)) = N3.frac (2095858074239452719831565025430120976156481133561929653845261818351300241356316137859689929800467966425749468995921802805098017654244639) (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (367540542931 : Int) * 6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 ≤ (2095858069724242918785761660737986007035132636668649223640013648562261995028931011251167051879814275541650133171519507049421796541513441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6259188149640140237585379228715587761828165751667576855474486238781429267347794674356200391937736850656428452341778394973730672492937216 rfl
  have hInt115 : (2095858069724242918785761660737986007035132636668649223640013648562261995028931011251167051879814275541650133171519507049421796541513441 : Int) * 1099511627776 < ((367540542931 : Int)+1) * 6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10651633059226868535455889860020121474413548134075502007709956342401029283192284799940271160459475889238461170669605026269327507062783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogK : Rat) * L2.lo))) = N3.frac (367540542931) 1099511627776 := root129_rdn_cert (367540542931 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((367540543724 : Int)-1) * 6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 < (2095858074239452719831565025430120976156481133561929653845261818351300241356316137859689929800467966425749468995921802805098017654244639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5071758349761756836151050320139526477487005080176882672365368441651508698594962840166865052124639514457272059077900262249308182611492863 rfl
  have hInt119 : (2095858074239452719831565025430120976156481133561929653845261818351300241356316137859689929800467966425749468995921802805098017654244639 : Int) * 1099511627776 ≤ (367540543724 : Int) * 6269839782699367106120835118575607883302579299801652357482196195123830296630986959156140663098196326545666913512448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1198081432937610269969784798436081405815574219624769685116827753472321598036024118989275610973556812088394854434547737750691817388507136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogUp - q11EdgeS004G034082P07LogDown) / q11EdgeS004G034082P07LogDown)) + ((q11EdgeS004G034082P07LogK : Rat) * L2.hi))) = N3.frac (367540543724) 1099511627776 := root129_rup_cert (367540543724 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082P07LogPositive.lo = N3.frac (367540542931) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G034082P07LogPositive.hi = N3.frac (91885135931) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (367540542931 : Int) * 1099511627776 = (367540542931 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogK : Rat) * L2.lo))) = q11EdgeS004G034082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (367540543724 : Int) * 274877906944 = (91885135931 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082P07LogY * q11EdgeS004G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P07LogY) * q11EdgeS004G034082P07LogP6) / ((1 : Rat) - (q11EdgeS004G034082P07LogY ^ 2))))) + ((q11EdgeS004G034082P07LogUp - q11EdgeS004G034082P07LogDown) / q11EdgeS004G034082P07LogDown)) + ((q11EdgeS004G034082P07LogK : Rat) * L2.hi))) = q11EdgeS004G034082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082P07LogValue : QI := ⟨((367540542931 : Rat) / 1099511627776), ((91885135931 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082P07LogValue_exact : logI q11EdgeS004G034082P07LogArgument = q11EdgeS004G034082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P07LogArgument q11EdgeS004G034082P07LogK q11EdgeS004G034082P07LogPositive q11EdgeS004G034082P07LogValue q11EdgeS004G034082P07LogK_exact q11EdgeS004G034082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P07LogArgument = N3.frac (1544846269410207912152609300190996594889) (1105887551488817072144055637710750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1105887551488817072144055637710750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105887551488817072144055637710750390624 rfl
  have hInt7 : (0 : Int) * 1105887551488817072144055637710750390625 < (1544846269410207912152609300190996594889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1544846269410207912152609300190996594888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P07LogPositive.lo = N3.frac (367540542931) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082P07LogPositive.hi = N3.frac (91885135931) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G034082P07LogValue.lo = N3.frac (367540542931) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082P07LogValue.hi = N3.frac (91885135931) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (367540542931 : Int) * 1099511627776 = (367540542931 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082P07LogPositive.lo = q11EdgeS004G034082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91885135931 : Int) * 274877906944 = (91885135931 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G034082P07LogPositive.hi = q11EdgeS004G034082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P07AtanMagnitude : Rat := ((21508367290295618083 : Rat) / 32897361686250000000)
def q11EdgeS004G034082P07AtanReduced : Rat := ((21508367290295618083 : Rat) / 32897361686250000000)
def q11EdgeS004G034082P07AtanRatio : Rat := ((-12658615897567527668 : Rat) / 196114548615886854249)
def q11EdgeS004G034082P07AtanDown : Rat := ((-70970233821 : Rat) / 1099511627776)
def q11EdgeS004G034082P07AtanUp : Rat := ((-17742558455 : Rat) / 274877906944)
def q11EdgeS004G034082P07AtanIndex : Nat := 3
theorem q11EdgeS004G034082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P07AtanArgument = q11EdgeS004G034082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P07AtanArgument = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt5 : (0 : Int) * 32897361686250000000 ≤ (21508367290295618083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21508367290295618083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P07AtanMagnitude = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hInt8 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21508367290295618083 : Int) * 32897361686250000000 = (21508367290295618083 : Int) * 32897361686250000000 := rfl
  have hBridge11 : q11EdgeS004G034082P07AtanArgument = q11EdgeS004G034082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P07AtanMagnitude = q11EdgeS004G034082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P07AtanMagnitude = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (21508367290295618083 : Int) * 1 ≤ (1 : Int) * 32897361686250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11388994395954381917 rfl
  have hBridge6 : q11EdgeS004G034082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P07AtanReduced = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hInt8 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21508367290295618083 : Int) * 32897361686250000000 = (21508367290295618083 : Int) * 32897361686250000000 := rfl
  have hBridge11 : q11EdgeS004G034082P07AtanMagnitude = q11EdgeS004G034082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P07AtanIndex_exact : atIdx q11EdgeS004G034082P07AtanReduced = q11EdgeS004G034082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P07AtanReduced = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt12 : (1 : Int) * 32897361686250000000 ≤ (21508367290295618083 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139169576636114944664 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt24 : (3 : Int) * 32897361686250000000 ≤ (21508367290295618083 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73374853263614944664 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt36 : (5 : Int) * 32897361686250000000 ≤ (21508367290295618083 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7580129891114944664 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P07AtanIndex]
theorem q11EdgeS004G034082P07AtanRatio_exact : (q11EdgeS004G034082P07AtanReduced - (q11EdgeS004G034082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P07AtanReduced * ((q11EdgeS004G034082P07AtanIndex : Rat) / 4)) = q11EdgeS004G034082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P07AtanReduced = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21508367290295618083 : Int) * 4 - (3 : Int) * 32897361686250000000) * (32897361686250000000 : Int) = (-3164653974391881917 : Int) * 32897361686250000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P07AtanReduced - ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3164653974391881917) (32897361686250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43863148915000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21508367290295618083 : Int) * (3 : Int) * (43863148915000000000 : Int) = (21508367290295618083 : Int) * 32897361686250000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P07AtanReduced * ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (21508367290295618083) (43863148915000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43863148915000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43863148915000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 43863148915000000000 + (21508367290295618083 : Int) * 1) * (43863148915000000000 : Int) = (65371516205295618083 : Int) * 1 * 43863148915000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P07AtanReduced * ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (65371516205295618083) (43863148915000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32897361686250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43863148915000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196114548615886854249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65371516205295618083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3164653974391881917 : Int) * 43863148915000000000 * (196114548615886854249 : Int) = (-12658615897567527668 : Int) * 32897361686250000000 * (65371516205295618083 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P07AtanReduced - ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P07AtanReduced * ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12658615897567527668) (196114548615886854249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P07AtanRatio = N3.frac (-12658615897567527668) (196114548615886854249) := rfl
  have hInt35 : (196114548615886854249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (196114548615886854249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12658615897567527668 : Int) * 196114548615886854249 = (-12658615897567527668 : Int) * 196114548615886854249 := rfl
  have hBridge38 : ((q11EdgeS004G034082P07AtanReduced - ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P07AtanReduced * ((q11EdgeS004G034082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P07AtanDown_exact : rdn q11EdgeS004G034082P07AtanRatio = q11EdgeS004G034082P07AtanDown := by
  have hBridge1 : q11EdgeS004G034082P07AtanRatio = N3.frac (-12658615897567527668) (196114548615886854249) := rfl
  have hInt2 : 0 < (196114548615886854249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-70970233821 : Int) * 196114548615886854249 ≤ (-12658615897567527668 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43738336209080049061 rfl
  have hInt4 : (-12658615897567527668 : Int) * 1099511627776 < ((-70970233821 : Int)+1) * 196114548615886854249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152376212406806805187 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P07AtanRatio) = N3.frac (-70970233821) 1099511627776 := root129_rdn_cert (-70970233821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70970233821 : Int) * 1099511627776 = (-70970233821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P07AtanRatio) = q11EdgeS004G034082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P07AtanUp_exact : rup q11EdgeS004G034082P07AtanRatio = q11EdgeS004G034082P07AtanUp := by
  have hBridge1 : q11EdgeS004G034082P07AtanRatio = N3.frac (-12658615897567527668) (196114548615886854249) := rfl
  have hInt2 : 0 < (196114548615886854249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-70970233820 : Int)-1) * 196114548615886854249 < (-12658615897567527668 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43738336209080049060 rfl
  have hInt4 : (-12658615897567527668 : Int) * 1099511627776 ≤ (-70970233820 : Int) * 196114548615886854249 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152376212406806805188 rfl
  have hBridge5 : (rup q11EdgeS004G034082P07AtanRatio) = N3.frac (-70970233820) 1099511627776 := root129_rup_cert (-70970233820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P07AtanUp = N3.frac (-17742558455) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70970233820 : Int) * 274877906944 = (-17742558455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P07AtanRatio) = q11EdgeS004G034082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P07AtanH0 : Rat := ((992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G034082P07AtanH1 : Rat := ((820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G034082P07AtanH2 : Rat := ((135643662535653252035660471240366718411903658844146982047581002572632323477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G034082P07AtanH3 : Rat := ((16024600078655489203798879276971754556499360233655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G034082P07AtanH4 : Rat := ((13252853048963454211427567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G034082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P07AtanP1 : Rat := ((5036774088607412260041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G034082P07AtanP2 : Rat := ((25369093219667028408585002888864115405321681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G034082P07AtanP3 : Rat := ((127778391380284878924069578291185088398149326455092615014827248921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G034082P07AtanP4 : Rat := ((643590890788155593715673243243815523038770479975821629770731339341743709040295088665761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G034082P07AtanP5 : Rat := ((3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G034082P07AtanP6 : Rat := ((16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G034082P07AtanH6_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 6 0 = q11EdgeS004G034082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P07AtanH5_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 5 1 = q11EdgeS004G034082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5036774088607412260041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH6)) = q11EdgeS004G034082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P07AtanDown ^ 2) 5 0 q11EdgeS004G034082P07AtanH6 q11EdgeS004G034082P07AtanH5 q11EdgeS004G034082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da749d1b3e78baf4 : q11EdgeS004G034082P07AtanH4 = N3.frac (13252853048963454211427567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanH4_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 4 2 = q11EdgeS004G034082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH4 = N3.frac (13252853048963454211427567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da749d1b3e78baf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5036774088607412260041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5036774088607412260041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH5) = N3.frac (-5036774088607412260041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5036774088607412260041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252853048963454211427567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH5)) = N3.frac (13252853048963454211427567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252853048963454211427567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252853048963454211427567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH5)) = q11EdgeS004G034082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P07AtanDown ^ 2) 4 1 q11EdgeS004G034082P07AtanH5 q11EdgeS004G034082P07AtanH4 q11EdgeS004G034082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8973dd051a2c3b7c : q11EdgeS004G034082P07AtanH3 = N3.frac (16024600078655489203798879276971754556499360233655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanH3_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 3 3 = q11EdgeS004G034082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH3 = N3.frac (16024600078655489203798879276971754556499360233655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8973dd051a2c3b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P07AtanH4 = N3.frac (13252853048963454211427567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da749d1b3e78baf4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5036774088607412260041 : Int) * (13252853048963454211427567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7416847426348985205950554701051237102271105583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH4) = N3.frac (-7416847426348985205950554701051237102271105583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7416847426348985205950554701051237102271105583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16024600078655489203798879276971754556499360233655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH4)) = N3.frac (16024600078655489203798879276971754556499360233655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16024600078655489203798879276971754556499360233655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16024600078655489203798879276971754556499360233655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH4)) = q11EdgeS004G034082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P07AtanDown ^ 2) 3 2 q11EdgeS004G034082P07AtanH4 q11EdgeS004G034082P07AtanH3 q11EdgeS004G034082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_be906cc1c1f60208 : q11EdgeS004G034082P07AtanH2 = N3.frac (135643662535653252035660471240366718411903658844146982047581002572632323477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanH2_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 2 4 = q11EdgeS004G034082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH2 = N3.frac (135643662535653252035660471240366718411903658844146982047581002572632323477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be906cc1c1f60208
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P07AtanH3 = N3.frac (16024600078655489203798879276971754556499360233655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8973dd051a2c3b7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5036774088607412260041 : Int) * (16024600078655489203798879276971754556499360233655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-80712290456468268450687263367601461362520243055135545556534985379879855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH3) = N3.frac (-80712290456468268450687263367601461362520243055135545556534985379879855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-80712290456468268450687263367601461362520243055135545556534985379879855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135643662535653252035660471240366718411903658844146982047581002572632323477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH3)) = N3.frac (135643662535653252035660471240366718411903658844146982047581002572632323477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135643662535653252035660471240366718411903658844146982047581002572632323477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135643662535653252035660471240366718411903658844146982047581002572632323477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH3)) = q11EdgeS004G034082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P07AtanDown ^ 2) 2 3 q11EdgeS004G034082P07AtanH3 q11EdgeS004G034082P07AtanH2 q11EdgeS004G034082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_418e5e5372d292cb : q11EdgeS004G034082P07AtanH1 = N3.frac (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanH1_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 1 5 = q11EdgeS004G034082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH1 = N3.frac (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_418e5e5372d292cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P07AtanH2 = N3.frac (135643662535653252035660471240366718411903658844146982047581002572632323477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be906cc1c1f60208
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5036774088607412260041 : Int) * (135643662535653252035660471240366718411903658844146982047581002572632323477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-683206484743386299627167776068640217676907090598804597416337532989206455409846898833693553282557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH2) = N3.frac (-683206484743386299627167776068640217676907090598804597416337532989206455409846898833693553282557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-683206484743386299627167776068640217676907090598804597416337532989206455409846898833693553282557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH2)) = N3.frac (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH2)) = q11EdgeS004G034082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P07AtanDown ^ 2) 1 4 q11EdgeS004G034082P07AtanH2 q11EdgeS004G034082P07AtanH1 q11EdgeS004G034082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dba217db352f9cd9 : q11EdgeS004G034082P07AtanH0 = N3.frac (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanH0_exact : hsum (-q11EdgeS004G034082P07AtanDown ^ 2) 0 6 = q11EdgeS004G034082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge8 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (-5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P07AtanH0 = N3.frac (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dba217db352f9cd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P07AtanH1 = N3.frac (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_418e5e5372d292cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5036774088607412260041 : Int) * (820305389375320222823201853547071643469010519835514902637362006412586975059317071062339322810734089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1377230976650208985167521688957531363179751232214595780313667393720834680262135425244368271988186972200793096497923745883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH1) = N3.frac (-1377230976650208985167521688957531363179751232214595780313667393720834680262135425244368271988186972200793096497923745883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1377230976650208985167521688957531363179751232214595780313667393720834680262135425244368271988186972200793096497923745883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH1)) = N3.frac (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P07AtanDown ^ 2)) * q11EdgeS004G034082P07AtanH1)) = q11EdgeS004G034082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P07AtanDown ^ 2) 0 5 q11EdgeS004G034082P07AtanH1 q11EdgeS004G034082P07AtanH0 q11EdgeS004G034082P07AtanH1_exact hBridge33
theorem q11EdgeS004G034082P07AtanP0_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb21256f44534491 : q11EdgeS004G034082P07AtanP1 = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanP1_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP1 = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb21256f44534491
  have hBridge2 : q11EdgeS004G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge10 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5036774088607412260041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07AtanP0 * (q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5036774088607412260041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5036774088607412260041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P07AtanP0 * (q11EdgeS004G034082P07AtanDown ^ 2)) = q11EdgeS004G034082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07AtanDown ^ 2) 0 q11EdgeS004G034082P07AtanP0 q11EdgeS004G034082P07AtanP1 q11EdgeS004G034082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03bce5db89ad1b33 : q11EdgeS004G034082P07AtanP2 = N3.frac (25369093219667028408585002888864115405321681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanP2_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP2 = N3.frac (25369093219667028408585002888864115405321681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03bce5db89ad1b33
  have hBridge2 : q11EdgeS004G034082P07AtanP1 = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb21256f44534491
  have hBridge3 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge10 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5036774088607412260041 : Int) * (5036774088607412260041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25369093219667028408585002888864115405321681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07AtanP1 * (q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (25369093219667028408585002888864115405321681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25369093219667028408585002888864115405321681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25369093219667028408585002888864115405321681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P07AtanP1 * (q11EdgeS004G034082P07AtanDown ^ 2)) = q11EdgeS004G034082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07AtanDown ^ 2) 1 q11EdgeS004G034082P07AtanP1 q11EdgeS004G034082P07AtanP2 q11EdgeS004G034082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_177020d475cee902 : q11EdgeS004G034082P07AtanP3 = N3.frac (127778391380284878924069578291185088398149326455092615014827248921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanP3_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP3 = N3.frac (127778391380284878924069578291185088398149326455092615014827248921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_177020d475cee902
  have hBridge2 : q11EdgeS004G034082P07AtanP2 = N3.frac (25369093219667028408585002888864115405321681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03bce5db89ad1b33
  have hBridge3 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge10 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25369093219667028408585002888864115405321681 : Int) * (5036774088607412260041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (127778391380284878924069578291185088398149326455092615014827248921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07AtanP2 * (q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (127778391380284878924069578291185088398149326455092615014827248921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127778391380284878924069578291185088398149326455092615014827248921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (127778391380284878924069578291185088398149326455092615014827248921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P07AtanP2 * (q11EdgeS004G034082P07AtanDown ^ 2)) = q11EdgeS004G034082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07AtanDown ^ 2) 2 q11EdgeS004G034082P07AtanP2 q11EdgeS004G034082P07AtanP3 q11EdgeS004G034082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c019f35a3fbd9c07 : q11EdgeS004G034082P07AtanP4 = N3.frac (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanP4_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP4 = N3.frac (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c019f35a3fbd9c07
  have hBridge2 : q11EdgeS004G034082P07AtanP3 = N3.frac (127778391380284878924069578291185088398149326455092615014827248921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_177020d475cee902
  have hBridge3 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge10 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127778391380284878924069578291185088398149326455092615014827248921 : Int) * (5036774088607412260041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07AtanP3 * (q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P07AtanP3 * (q11EdgeS004G034082P07AtanDown ^ 2)) = q11EdgeS004G034082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07AtanDown ^ 2) 3 q11EdgeS004G034082P07AtanP3 q11EdgeS004G034082P07AtanP4 q11EdgeS004G034082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_373d52fc178c1718 : q11EdgeS004G034082P07AtanP5 = N3.frac (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanP5_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP5 = N3.frac (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_373d52fc178c1718
  have hBridge2 : q11EdgeS004G034082P07AtanP4 = N3.frac (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c019f35a3fbd9c07
  have hBridge3 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge10 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (643590890788155593715673243243815523038770479975821629770731339341743709040295088665761 : Int) * (5036774088607412260041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07AtanP4 * (q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P07AtanP4 * (q11EdgeS004G034082P07AtanDown ^ 2)) = q11EdgeS004G034082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07AtanDown ^ 2) 4 q11EdgeS004G034082P07AtanP4 q11EdgeS004G034082P07AtanP5 q11EdgeS004G034082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9b03e40af535bdd : q11EdgeS004G034082P07AtanP6 = N3.frac (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanP6_exact : (q11EdgeS004G034082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P07AtanP6 = N3.frac (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9b03e40af535bdd
  have hBridge2 : q11EdgeS004G034082P07AtanP5 = N3.frac (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_373d52fc178c1718
  have hBridge3 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-70970233821 : Int) * (-70970233821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5036774088607412260041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P07AtanDown ^ 2) = (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanDown) := pow_two q11EdgeS004G034082P07AtanDown
  have hBridge10 : (q11EdgeS004G034082P07AtanDown ^ 2) = N3.frac (5036774088607412260041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3241621922385544989254792627978164354136444493766599332647137141980961581934165094027327060544990372265156201 : Int) * (5036774088607412260041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P07AtanP5 * (q11EdgeS004G034082P07AtanDown ^ 2)) = N3.frac (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P07AtanP5 * (q11EdgeS004G034082P07AtanDown ^ 2)) = q11EdgeS004G034082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P07AtanDown ^ 2) 5 q11EdgeS004G034082P07AtanP5 q11EdgeS004G034082P07AtanP6 q11EdgeS004G034082P07AtanP5_exact hBridge19
def q11EdgeS004G034082P07AtanSeries : QI := ⟨((-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381 : Rat) / (5005 * 2 ^ 520)), ((-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G034082P07AtanShifted : QI := ⟨((948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Rat) / (477313995361328125 * 2 ^ 520)), ((948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G034082P07AtanPositive : QI := ⟨((948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Rat) / (477313995361328125 * 2 ^ 520)), ((948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G034082P07AtanValue : QI := ⟨((636665033743 : Rat) / 1099511627776), ((636665033745 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95ab1e74f2ae20c7 : q11EdgeS004G034082P07AtanSeries.lo = N3.frac (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b362c3d18a3876a : q11EdgeS004G034082P07AtanSeries.hi = N3.frac (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanSeries_exact : atser q11EdgeS004G034082P07AtanRatio = q11EdgeS004G034082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P07AtanRatio q11EdgeS004G034082P07AtanDown q11EdgeS004G034082P07AtanUp q11EdgeS004G034082P07AtanH0 q11EdgeS004G034082P07AtanP6 q11EdgeS004G034082P07AtanSeries
    q11EdgeS004G034082P07AtanDown_exact q11EdgeS004G034082P07AtanUp_exact q11EdgeS004G034082P07AtanH0_exact q11EdgeS004G034082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P07AtanDown = N3.frac (-70970233821) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P07AtanUp = N3.frac (-17742558455) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G034082P07AtanH0 = N3.frac (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dba217db352f9cd9
  have hBridge7 : q11EdgeS004G034082P07AtanP6 = N3.frac (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9b03e40af535bdd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-70970233821 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70970233820 rfl
  have hBridge11 : q11EdgeS004G034082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-70970233821 : Int) * (992788972086809598032361359532202040253756979007036456659490184874428499796221724507169092740864878130621928113009861203877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-70458465483911119482263707210765825975822386973839965733395350999192708154284106640633636502603614162696907618330163161717907241724017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanH0) = N3.frac (-70458465483911119482263707210765825975822386973839965733395350999192708154284106640633636502603614162696907618330163161717907241724017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082P07AtanDown) = N3.frac (70970233821) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-70970233821) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (70970233821 : Int) * (16327317303733261045711432910486578699270701781398447875398113041514204211788621041787950318289766665694522461647484140565295664241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) = N3.frac (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) / (13 : Rat)) = N3.frac (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-70458465483911119482263707210765825975822386973839965733395350999192708154284106640633636502603614162696907618330163161717907241724017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanH0) - (((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) / (13 : Rat))) = N3.frac (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-70458465483911119482263707210765825975822386973839965733395350999192708154284106640633636502603614162696907618330163161717907241724017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1158753526715608812628971362950187053169559747600609074083484756018452552803381439962851445989356113095871798462058454332308264409181278494861 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1107327755741041583031543247988124894471741147992305820468442588389961653177226624095170814332768324500650844354483426052190397486168930617776026462255326055411 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanH0) + (((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) / (13 : Rat))) = N3.frac (-1107327755741041583031543247988124894471741147992305820468442588389961653177226624095170814332768324500650844354483426052190397486168930617776026462255326055411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17742558455 : Int) * 1099511627776 - (-70970233821 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G034082P07AtanUp - q11EdgeS004G034082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1107327755741041583031543247988124894471741147992305820468442588389961653177226624095170814332768324500650844354483426052190397486168930617776026462255326055411 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanH0) + (((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P07AtanUp - q11EdgeS004G034082P07AtanDown)) = N3.frac (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082P07AtanSeries.lo = N3.frac (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ab1e74f2ae20c7
  have hBridge53 : q11EdgeS004G034082P07AtanSeries.hi = N3.frac (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b362c3d18a3876a
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanH0) - (((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) / (13 : Rat))) = q11EdgeS004G034082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082P07AtanDown * q11EdgeS004G034082P07AtanH0) + (((-q11EdgeS004G034082P07AtanDown) * q11EdgeS004G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P07AtanUp - q11EdgeS004G034082P07AtanDown)) = q11EdgeS004G034082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_885c2e12519db000 : q11EdgeS004G034082P07AtanShifted.lo = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f498d6090a3026b4 : q11EdgeS004G034082P07AtanShifted.hi = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanShifted_exact : atanS q11EdgeS004G034082P07AtanReduced = q11EdgeS004G034082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P07AtanReduced q11EdgeS004G034082P07AtanRatio q11EdgeS004G034082P07AtanIndex q11EdgeS004G034082P07AtanSeries q11EdgeS004G034082P07AtanShifted
    q11EdgeS004G034082P07AtanIndex_exact q11EdgeS004G034082P07AtanRatio_exact q11EdgeS004G034082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P07AtanSeries.lo = N3.frac (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ab1e74f2ae20c7
  have hBridge9 : q11EdgeS004G034082P07AtanSeries.hi = N3.frac (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b362c3d18a3876a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1107327755741042475271758819006910618779690619636336761029448240858948697460488758303636472936477095896264256158690509873475213271178766495139621531839767098381 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P07AtanSeries.lo) = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1107327755725417231537211706870060000336626350632034086764404407779911572594301638542377887404066192454818067038828492261927757338577213499501188594297343724531 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P07AtanSeries.hi) = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P07AtanShifted.lo = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_885c2e12519db000
  have hBridge21 : q11EdgeS004G034082P07AtanShifted.hi = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f498d6090a3026b4
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P07AtanSeries.lo) = q11EdgeS004G034082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P07AtanSeries.hi) = q11EdgeS004G034082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_32a37e695dda658b : q11EdgeS004G034082P07AtanPositive.lo = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49d2dc3fbec0dad7 : q11EdgeS004G034082P07AtanPositive.hi = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P07AtanPositive_exact : atanP q11EdgeS004G034082P07AtanMagnitude = q11EdgeS004G034082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P07AtanMagnitude q11EdgeS004G034082P07AtanReduced q11EdgeS004G034082P07AtanShifted q11EdgeS004G034082P07AtanPositive
    q11EdgeS004G034082P07AtanReduced_exact q11EdgeS004G034082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P07AtanMagnitude = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hInt5 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (21508367290295618083 : Int) * 1 ≤ (1 : Int) * 32897361686250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11388994395954381917 rfl
  have hBridge8 : q11EdgeS004G034082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P07AtanShifted.lo = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_885c2e12519db000
  have hBridge10 : q11EdgeS004G034082P07AtanShifted.hi = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f498d6090a3026b4
  have hBridge11 : q11EdgeS004G034082P07AtanPositive.lo = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32a37e695dda658b
  have hBridge12 : q11EdgeS004G034082P07AtanPositive.hi = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49d2dc3fbec0dad7
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G034082P07AtanShifted.lo = q11EdgeS004G034082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G034082P07AtanShifted.hi = q11EdgeS004G034082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G034082P07AtanValue_exact : atanI q11EdgeS004G034082P07AtanArgument = q11EdgeS004G034082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P07AtanArgument q11EdgeS004G034082P07AtanMagnitude q11EdgeS004G034082P07AtanPositive q11EdgeS004G034082P07AtanValue
    q11EdgeS004G034082P07AtanMagnitude_exact q11EdgeS004G034082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P07AtanArgument = N3.frac (21508367290295618083) (32897361686250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32897361686250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32897361686249999999 rfl
  have hInt7 : (0 : Int) * 32897361686250000000 ≤ (21508367290295618083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21508367290295618083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P07AtanPositive.lo = N3.frac (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32a37e695dda658b
  have hBridge10 : q11EdgeS004G034082P07AtanPositive.hi = N3.frac (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49d2dc3fbec0dad7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (636665033743 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1226031876821690998718331872971824093623832111328782483475174301792011623700121897038788848568974738340830738686634429499969953505414410335678683241008596550197710005706162176 rfl
  have hInt13 : (948665454040792031315057730681212806939552108942233748372927934843109883975814530291544812466640418169007101921404918820299550289976994151636591532970710173815268518001355651 : Int) * 1099511627776 < ((636665033743 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 412300122430328007223269570290389282060597232715771443661213027940103341400417717680287832640140292313188046719209386040143283395801228887512244817474091449802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P07AtanPositive.lo) = N3.frac (636665033743) 1099511627776 := root129_rdn_cert (636665033743 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((636665033745 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1226125436790684341712853669842406229962438000589915513975317616322141718951510307943905459337391518657653350388217461775879086406987906432756085943818678028616121613302104063 rfl
  have hInt17 : (948665454042282170680418588480869433569839896928417283070580808351338734021323560115598615657717034238026695600891890449955210914658346179803966211822001284330001499282494589 : Int) * 1099511627776 ≤ (636665033745 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 412206562461334664228747773419807145721991343454638413161069713409973246149029306775171221871723511996365435017626353764234150494227732790434842114664009971383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS004G034082P07AtanPositive.hi) = N3.frac (636665033745) 1099511627776 := root129_rup_cert (636665033745 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P07AtanValue.lo = N3.frac (636665033743) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P07AtanValue.hi = N3.frac (636665033745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (636665033743 : Int) * 1099511627776 = (636665033743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P07AtanPositive.lo) = q11EdgeS004G034082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (636665033745 : Int) * 1099511627776 = (636665033745 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P07AtanPositive.hi) = q11EdgeS004G034082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P07 : EV := ⟨⟨((37543306937 : Rat) / 1099511627776), ((37543307197 : Rat) / 1099511627776)⟩, ⟨((367540542931 : Rat) / 2199023255552), ((91885135931 : Rat) / 549755813888)⟩, ⟨((636665033743 : Rat) / 1099511627776), ((636665033745 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082P07AtU_exact : edge q11EdgeS004G034082P07U q11EdgeS004G034082Y = q11EdgeS004G034082P07 := by
  refine q11Edge082_exact q11EdgeS004G034082P07U q11EdgeS004G034082Y q11EdgeS004G034082P07LogArgument q11EdgeS004G034082P07AtanArgument q11EdgeS004G034082P07LogValue q11EdgeS004G034082P07AtanValue q11EdgeS004G034082P07
    q11EdgeS004G034082P07LogArgument_exact q11EdgeS004G034082P07AtanArgument_exact q11EdgeS004G034082P07LogValue_exact q11EdgeS004G034082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P07U = N3.frac (21508367290295618083) (33254887633080600625) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (33254887633080600625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33254887633080600624 rfl
  have hInt18 : (0 : Int) * 33254887633080600625 ≤ (21508367290295618083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21508367290295618083 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P07LogValue.lo = N3.frac (367540542931) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082P07LogValue.hi = N3.frac (91885135931) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (367540542931 : Int) * (2199023255552 : Int) = (367540542931 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) = N3.frac (367540542931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (91885135931 : Int) * (549755813888 : Int) = (91885135931 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) = N3.frac (91885135931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P07AtanValue.lo = N3.frac (636665033743) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P07AtanValue.hi = N3.frac (636665033745) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((367540542931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1831482712621 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1831482712621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21508367290295618083 : Int) * (-1831482712621 : Int) * (73128271265912846037203025920000 : Int) = (-39392202868879405975642659925543 : Int) * 33254887633080600625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) - (1 : Rat))) = N3.frac (-39392202868879405975642659925543) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (636665033743 : Int) * (457051695411955287732518912 : Int) = (261807498600400395364171875 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.lo) = N3.frac (261807498600400395364171875) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (73128271265912846037203025920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-39392202868879405975642659925543 : Int) * 457051695411955287732518912 + (261807498600400395364171875 : Int) * 73128271265912846037203025920000) * (73128271265912846037203025920000 : Int) = (2496996907184657282624840074457 : Int) * 73128271265912846037203025920000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.lo)) = N3.frac (2496996907184657282624840074457) (73128271265912846037203025920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((91885135931 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-457870677957 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) - (1 : Rat)) = N3.frac (-457870677957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33254887633080600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18282067816478211509300756480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21508367290295618083 : Int) * (-457870677957 : Int) * (18282067816478211509300756480000 : Int) = (-9848050712955817678609558696431 : Int) * 33254887633080600625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) - (1 : Rat))) = N3.frac (-9848050712955817678609558696431) (18282067816478211509300756480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (636665033745 : Int) * (457051695411955287732518912 : Int) = (261807498601222829406328125 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.hi) = N3.frac (261807498601222829406328125) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18282067816478211509300756480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (18282067816478211509300756480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9848050712955817678609558696431 : Int) * 457051695411955287732518912 + (261807498601222829406328125 : Int) * 18282067816478211509300756480000) * (18282067816478211509300756480000 : Int) = (624249231093095497643566303569 : Int) * 18282067816478211509300756480000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.hi)) = N3.frac (624249231093095497643566303569) (18282067816478211509300756480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73128271265912846037203025920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (37543306937 : Int) * 73128271265912846037203025920000 ≤ (2496996907184657282624840074457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61876593965593469098166302277632 rfl
  have hInt80 : (2496996907184657282624840074457 : Int) * 1099511627776 < ((37543306937 : Int)+1) * 73128271265912846037203025920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11251677300319376939036723642367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.lo))) = N3.frac (37543306937) 1099511627776 := root129_rdn_cert (37543306937 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18282067816478211509300756480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((37543307197 : Int)-1) * 18282067816478211509300756480000 < (624249231093095497643566303569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4939376874353247007106918252543 rfl
  have hInt84 : (624249231093095497643566303569 : Int) * 1099511627776 ≤ (37543307197 : Int) * 18282067816478211509300756480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13342690942124964502193838227456 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.hi))) = N3.frac (37543307197) 1099511627776 := root129_rup_cert (37543307197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P07.g.lo = N3.frac (37543306937) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (37543306937 : Int) * 1099511627776 = (37543306937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.lo))) = q11EdgeS004G034082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P07.g.hi = N3.frac (37543307197) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37543307197 : Int) * 1099511627776 = (37543307197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P07AtanValue.hi))) = q11EdgeS004G034082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P07.l.lo = N3.frac (367540542931) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (367540542931 : Int) * 2199023255552 = (367540542931 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.lo) = q11EdgeS004G034082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P07.l.hi = N3.frac (91885135931) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (91885135931 : Int) * 549755813888 = (91885135931 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P07LogValue.hi) = q11EdgeS004G034082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P07.a.lo = N3.frac (636665033743) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (636665033743 : Int) * 1099511627776 = (636665033743 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P07AtanValue.lo = q11EdgeS004G034082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P07.a.hi = N3.frac (636665033745) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (636665033745 : Int) * 1099511627776 = (636665033745 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082P07AtanValue.hi = q11EdgeS004G034082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P07_exact : edge (q11EdgeS004G034082X - pinnedEdge 7) q11EdgeS004G034082Y = q11EdgeS004G034082P07 := by
  rw [q11EdgeS004G034082P07U_exact]
  exact q11EdgeS004G034082P07AtU_exact

end Li2Lean.P0.Q11Data
end
