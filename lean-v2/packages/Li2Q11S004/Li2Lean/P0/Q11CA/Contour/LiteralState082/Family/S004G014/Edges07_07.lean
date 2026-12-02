/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082P07U : Rat := ((704655921128878671427 : Rat) / 700454108274091380625)
def q11EdgeS004G014082P07LogArgument : Rat := ((743845522932090109549634412982788626216329 : Rat) / 490635957798052531127471799932918625390625)
def q11EdgeS004G014082P07AtanArgument : Rat := ((704655921128878671427 : Rat) / 497298256331250000000)
theorem q11EdgeS004G014082P07U_exact : q11EdgeS004G014082X - pinnedEdge 7 = q11EdgeS004G014082P07U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (36 : Int) * 5603632866192731045000) * (700454108274091380625 : Int) = (704655921128878671427 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 7) = N3.frac (704655921128878671427) (700454108274091380625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P07U = N3.frac (704655921128878671427) (700454108274091380625) := rfl
  have hInt9 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (704655921128878671427 : Int) * 700454108274091380625 = (704655921128878671427 : Int) * 700454108274091380625 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 7) = q11EdgeS004G014082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P07LogArgument_exact : q11EdgeS004G014082P07U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P07LogArgument := by
  have hBridge1 : q11EdgeS004G014082P07U = N3.frac (704655921128878671427) (700454108274091380625) := rfl
  have hInt2 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (704655921128878671427 : Int) * (704655921128878671427 : Int) * (490635957798052531127471799932918625390625 : Int) = (496539967181988478839907850482788626216329 : Int) * 700454108274091380625 * 700454108274091380625 := rfl
  have hBridge6 : (q11EdgeS004G014082P07U * q11EdgeS004G014082P07U) = N3.frac (496539967181988478839907850482788626216329) (490635957798052531127471799932918625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07U ^ 2) = (q11EdgeS004G014082P07U * q11EdgeS004G014082P07U) := pow_two q11EdgeS004G014082P07U
  have hBridge8 : (q11EdgeS004G014082P07U ^ 2) = N3.frac (496539967181988478839907850482788626216329) (490635957798052531127471799932918625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((496539967181988478839907850482788626216329 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 490635957798052531127471799932918625390625) * (490635957798052531127471799932918625390625 : Int) = (743845522932090109549634412982788626216329 : Int) * 490635957798052531127471799932918625390625 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P07U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (743845522932090109549634412982788626216329) (490635957798052531127471799932918625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P07LogArgument = N3.frac (743845522932090109549634412982788626216329) (490635957798052531127471799932918625390625) := rfl
  have hInt23 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (743845522932090109549634412982788626216329 : Int) * 490635957798052531127471799932918625390625 = (743845522932090109549634412982788626216329 : Int) * 490635957798052531127471799932918625390625 := rfl
  have hBridge26 : ((q11EdgeS004G014082P07U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P07AtanArgument_exact : q11EdgeS004G014082P07U / q11EdgeS004G014082Y = q11EdgeS004G014082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P07U = N3.frac (704655921128878671427) (700454108274091380625) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497298256331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (704655921128878671427 : Int) * 1120726573238546209 * (497298256331250000000 : Int) = (704655921128878671427 : Int) * 700454108274091380625 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P07U / q11EdgeS004G014082Y) = N3.frac (704655921128878671427) (497298256331250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P07AtanArgument = N3.frac (704655921128878671427) (497298256331250000000) := rfl
  have hInt10 : (497298256331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (497298256331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (704655921128878671427 : Int) * 497298256331250000000 = (704655921128878671427 : Int) * 497298256331250000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P07U / q11EdgeS004G014082Y) = q11EdgeS004G014082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P07LogK : Int := 1
def q11EdgeS004G014082P07LogDown : Rat := ((833476214629 : Rat) / 1099511627776)
def q11EdgeS004G014082P07LogUp : Rat := ((416738107315 : Rat) / 549755813888)
def q11EdgeS004G014082P07LogY : Rat := ((-266035413147 : Rat) / 1932987842405)
theorem q11EdgeS004G014082P07LogK_exact : logRed q11EdgeS004G014082P07LogArgument = q11EdgeS004G014082P07LogK := by
  have hBridge1 : q11EdgeS004G014082P07LogArgument = N3.frac (743845522932090109549634412982788626216329) (490635957798052531127471799932918625390625) := rfl
  have hInt2 : (490635957798052531127471799932918625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (236288788539434790146887830757871548499019 : Int) * 743845522932090109549634412982788626216329 + (-358233746794502840508718727722491264767714 : Int) * 490635957798052531127471799932918625390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P07LogArgument.num = (743845522932090109549634412982788626216329 : Int) ∧ q11EdgeS004G014082P07LogArgument.den = (490635957798052531127471799932918625390625 : Nat) := N3.canonical hInt2 (236288788539434790146887830757871548499019) (-358233746794502840508718727722491264767714) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 743845522932090109549634412982788626216329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (743845522932090109549634412982788626216329 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 743845522932090109549634412982788626216329 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 490635957798052531127471799932918625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (490635957798052531127471799932918625390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 490635957798052531127471799932918625390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (981271915596105062254943599865837250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (743845522932090109549634412982788626216329 : Int) * 1 * (981271915596105062254943599865837250781250 : Int) = (743845522932090109549634412982788626216329 : Int) * 490635957798052531127471799932918625390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P07LogArgument / pow2z (1 : Int)) = N3.frac (743845522932090109549634412982788626216329) (981271915596105062254943599865837250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (981271915596105062254943599865837250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981271915596105062254943599865837250781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (743845522932090109549634412982788626216329 : Int) * 3 ≤ (4 : Int) * 981271915596105062254943599865837250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1693551093588149920370871160514983124476013 rfl
  have hBridge42 : (q11EdgeS004G014082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (981271915596105062254943599865837250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981271915596105062254943599865837250781249 rfl
  have hInt45 : (2 : Int) * 981271915596105062254943599865837250781250 ≤ (743845522932090109549634412982788626216329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268992737604060204139016039216691377086487 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 743845522932090109549634412982788626216329 : Int) - (Nat.log2 490635957798052531127471799932918625390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G014082P07LogDown_exact : rdn (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK) = q11EdgeS004G014082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogArgument = N3.frac (743845522932090109549634412982788626216329) (490635957798052531127471799932918625390625) := rfl
  have hInt10 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981271915596105062254943599865837250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (743845522932090109549634412982788626216329 : Int) * 1 * (981271915596105062254943599865837250781250 : Int) = (743845522932090109549634412982788626216329 : Int) * 490635957798052531127471799932918625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK) = N3.frac (743845522932090109549634412982788626216329) (981271915596105062254943599865837250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (981271915596105062254943599865837250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (833476214629 : Int) * 981271915596105062254943599865837250781250 ≤ (743845522932090109549634412982788626216329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163097312393917126343685845918303772248054 rfl
  have hInt18 : (743845522932090109549634412982788626216329 : Int) * 1099511627776 < ((833476214629 : Int)+1) * 981271915596105062254943599865837250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818174603202187935911257753947533478533195 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK)) = N3.frac (833476214629) 1099511627776 := root129_rdn_cert (833476214629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P07LogDown = N3.frac (833476214629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833476214629 : Int) * 1099511627776 = (833476214629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK)) = q11EdgeS004G014082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P07LogUp_exact : rup (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK) = q11EdgeS004G014082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogArgument = N3.frac (743845522932090109549634412982788626216329) (490635957798052531127471799932918625390625) := rfl
  have hInt10 : (490635957798052531127471799932918625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981271915596105062254943599865837250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (743845522932090109549634412982788626216329 : Int) * 1 * (981271915596105062254943599865837250781250 : Int) = (743845522932090109549634412982788626216329 : Int) * 490635957798052531127471799932918625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK) = N3.frac (743845522932090109549634412982788626216329) (981271915596105062254943599865837250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (981271915596105062254943599865837250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((833476214630 : Int)-1) * 981271915596105062254943599865837250781250 < (743845522932090109549634412982788626216329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163097312393917126343685845918303772248053 rfl
  have hInt18 : (743845522932090109549634412982788626216329 : Int) * 1099511627776 ≤ (833476214630 : Int) * 981271915596105062254943599865837250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818174603202187935911257753947533478533196 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK)) = N3.frac (833476214630) 1099511627776 := root129_rup_cert (833476214630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P07LogUp = N3.frac (416738107315) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833476214630 : Int) * 549755813888 = (416738107315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P07LogArgument / pow2z q11EdgeS004G014082P07LogK)) = q11EdgeS004G014082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P07LogY_exact : logCoordinate q11EdgeS004G014082P07LogDown = q11EdgeS004G014082P07LogY := by
  have hBridge1 : q11EdgeS004G014082P07LogDown = N3.frac (833476214629) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((833476214629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-266035413147 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P07LogDown - (1 : Rat)) = N3.frac (-266035413147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((833476214629 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1932987842405 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P07LogDown + (1 : Rat)) = N3.frac (1932987842405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-266035413147 : Int) * 1099511627776 * (1932987842405 : Int) = (-266035413147 : Int) * 1099511627776 * (1932987842405 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P07LogDown - (1 : Rat)) / (q11EdgeS004G014082P07LogDown + (1 : Rat))) = N3.frac (-266035413147) (1932987842405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P07LogDown = ((q11EdgeS004G014082P07LogDown - (1 : Rat)) / (q11EdgeS004G014082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P07LogDown = N3.frac (-266035413147) (1932987842405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt23 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-266035413147 : Int) * 1932987842405 = (-266035413147 : Int) * 1932987842405 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P07LogDown = q11EdgeS004G014082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P07LogH0 : Rat := ((8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524 : Rat) / 8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875)
def q11EdgeS004G014082P07LogH1 : Rat := ((2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683 : Rat) / 6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625)
def q11EdgeS004G014082P07LogH2 : Rat := ((116337755739386385505899118192083825648761386683380479277824292061930121504 : Rat) / 573809085343395196750210957634976842242488236255520802274661141096495171875)
def q11EdgeS004G014082P07LogH3 : Rat := ((155868533670372432283017620526752801411760096960967 : Rat) / 1074996908449752607409842212807763293151480220448125)
def q11EdgeS004G014082P07LogH4 : Rat := ((41737835557175563102016756 : Rat) / 369907757889668174502218475)
def q11EdgeS004G014082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P07LogP1 : Rat := ((70774841048294980443609 : Rat) / 3736441998885537116184025)
def q11EdgeS004G014082P07LogP2 : Rat := ((5009078125411420126321478018386575762428944881 : Rat) / 13960998811035748148179768997503419391577665200625)
def q11EdgeS004G014082P07LogP3 : Rat := ((354516708124484649131856686544232901406126198723980052844339189715529 : Rat) / 52164462303945017886382814330452440203862566932320072934060103736045015625)
def q11EdgeS004G014082P07LogP4 : Rat := ((25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161 : Rat) / 194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625)
def q11EdgeS004G014082P07LogP5 : Rat := ((1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049 : Rat) / 728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625)
def q11EdgeS004G014082P07LogP6 : Rat := ((125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841 : Rat) / 2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625)
theorem q11EdgeS004G014082P07LogH6_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 6 0 = q11EdgeS004G014082P07LogH6 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P07LogH5_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 5 1 = q11EdgeS004G014082P07LogH5 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70774841048294980443609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3736441998885537116184025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH6)) = q11EdgeS004G014082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 5 0 q11EdgeS004G014082P07LogH6 q11EdgeS004G014082P07LogH5 q11EdgeS004G014082P07LogH6_exact hBridge32
theorem q11EdgeS004G014082P07LogH4_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 4 2 = q11EdgeS004G014082P07LogH4 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH4 = N3.frac (41737835557175563102016756) (369907757889668174502218475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41100861987740908278024275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70774841048294980443609 : Int) * (1 : Int) * (41100861987740908278024275 : Int) = (70774841048294980443609 : Int) * 3736441998885537116184025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH5) = N3.frac (70774841048294980443609) (41100861987740908278024275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41100861987740908278024275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369907757889668174502218475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41100861987740908278024275 + (70774841048294980443609 : Int) * 9) * (369907757889668174502218475 : Int) = (41737835557175563102016756 : Int) * 9 * 41100861987740908278024275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH5)) = N3.frac (41737835557175563102016756) (369907757889668174502218475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369907757889668174502218475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369907757889668174502218475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41737835557175563102016756 : Int) * 369907757889668174502218475 = (41737835557175563102016756 : Int) * 369907757889668174502218475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH5)) = q11EdgeS004G014082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 4 1 q11EdgeS004G014082P07LogH5 q11EdgeS004G014082P07LogH4 q11EdgeS004G014082P07LogH5_exact hBridge32
theorem q11EdgeS004G014082P07LogH3_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 3 3 = q11EdgeS004G014082P07LogH3 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH3 = N3.frac (155868533670372432283017620526752801411760096960967) (1074996908449752607409842212807763293151480220448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P07LogH4 = N3.frac (41737835557175563102016756) (369907757889668174502218475) := rfl
  have hInt19 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369907757889668174502218475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153570986921393229629977458972537613307354317206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70774841048294980443609 : Int) * (41737835557175563102016756 : Int) * (153570986921393229629977458972537613307354317206875 : Int) = (328220964139886093291451650602169729200825679156 : Int) * 3736441998885537116184025 * 369907757889668174502218475 := rfl
  have hBridge23 : ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH4) = N3.frac (328220964139886093291451650602169729200825679156) (153570986921393229629977458972537613307354317206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153570986921393229629977458972537613307354317206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1074996908449752607409842212807763293151480220448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153570986921393229629977458972537613307354317206875 + (328220964139886093291451650602169729200825679156 : Int) * 7) * (1074996908449752607409842212807763293151480220448125 : Int) = (155868533670372432283017620526752801411760096960967 : Int) * 7 * 153570986921393229629977458972537613307354317206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH4)) = N3.frac (155868533670372432283017620526752801411760096960967) (1074996908449752607409842212807763293151480220448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1074996908449752607409842212807763293151480220448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1074996908449752607409842212807763293151480220448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155868533670372432283017620526752801411760096960967 : Int) * 1074996908449752607409842212807763293151480220448125 = (155868533670372432283017620526752801411760096960967 : Int) * 1074996908449752607409842212807763293151480220448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH4)) = q11EdgeS004G014082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 3 2 q11EdgeS004G014082P07LogH4 q11EdgeS004G014082P07LogH3 q11EdgeS004G014082P07LogH4_exact hBridge32
theorem q11EdgeS004G014082P07LogH2_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 2 4 = q11EdgeS004G014082P07LogH2 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH2 = N3.frac (116337755739386385505899118192083825648761386683380479277824292061930121504) (573809085343395196750210957634976842242488236255520802274661141096495171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P07LogH3 = N3.frac (155868533670372432283017620526752801411760096960967) (1074996908449752607409842212807763293151480220448125) := rfl
  have hInt19 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1074996908449752607409842212807763293151480220448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70774841048294980443609 : Int) * (155868533670372432283017620526752801411760096960967 : Int) * (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) = (1575938670707346155856926665088457200263739432276318822892063842631087129 : Int) * 3736441998885537116184025 * 1074996908449752607409842212807763293151480220448125 := rfl
  have hBridge23 : ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH3) = N3.frac (1575938670707346155856926665088457200263739432276318822892063842631087129) (573809085343395196750210957634976842242488236255520802274661141096495171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 573809085343395196750210957634976842242488236255520802274661141096495171875 + (1575938670707346155856926665088457200263739432276318822892063842631087129 : Int) * 5) * (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) = (116337755739386385505899118192083825648761386683380479277824292061930121504 : Int) * 5 * 573809085343395196750210957634976842242488236255520802274661141096495171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH3)) = N3.frac (116337755739386385505899118192083825648761386683380479277824292061930121504) (573809085343395196750210957634976842242488236255520802274661141096495171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116337755739386385505899118192083825648761386683380479277824292061930121504 : Int) * 573809085343395196750210957634976842242488236255520802274661141096495171875 = (116337755739386385505899118192083825648761386683380479277824292061930121504 : Int) * 573809085343395196750210957634976842242488236255520802274661141096495171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH3)) = q11EdgeS004G014082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 2 3 q11EdgeS004G014082P07LogH3 q11EdgeS004G014082P07LogH2 q11EdgeS004G014082P07LogH3_exact hBridge32
theorem q11EdgeS004G014082P07LogH1_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 1 5 = q11EdgeS004G014082P07LogH1 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH1 = N3.frac (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683) (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P07LogH2 = N3.frac (116337755739386385505899118192083825648761386683380479277824292061930121504) (573809085343395196750210957634976842242488236255520802274661141096495171875) := rfl
  have hInt19 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (573809085343395196750210957634976842242488236255520802274661141096495171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2144004365819157307724144606575878912009886691051050803773012246812780213200432334950394336504296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70774841048294980443609 : Int) * (116337755739386385505899118192083825648761386683380479277824292061930121504 : Int) * (2144004365819157307724144606575878912009886691051050803773012246812780213200432334950394336504296875 : Int) = (8233786170370438510031740838158083101953535429558302770259325660961336163157711220734009190267936 : Int) * 3736441998885537116184025 * 573809085343395196750210957634976842242488236255520802274661141096495171875 := rfl
  have hBridge23 : ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH2) = N3.frac (8233786170370438510031740838158083101953535429558302770259325660961336163157711220734009190267936) (2144004365819157307724144606575878912009886691051050803773012246812780213200432334950394336504296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2144004365819157307724144606575878912009886691051050803773012246812780213200432334950394336504296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2144004365819157307724144606575878912009886691051050803773012246812780213200432334950394336504296875 + (8233786170370438510031740838158083101953535429558302770259325660961336163157711220734009190267936 : Int) * 3) * (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 : Int) = (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683 : Int) * 3 * 2144004365819157307724144606575878912009886691051050803773012246812780213200432334950394336504296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH2)) = N3.frac (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683) (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683 : Int) * 6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 = (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683 : Int) * 6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH2)) = q11EdgeS004G014082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 1 4 q11EdgeS004G014082P07LogH2 q11EdgeS004G014082P07LogH1 q11EdgeS004G014082P07LogH2_exact hBridge32
theorem q11EdgeS004G014082P07LogH0_exact : hsum (q11EdgeS004G014082P07LogY ^ 2) 0 6 = q11EdgeS004G014082P07LogH0 := by
  have hBridge1 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt2 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge6 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge8 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P07LogH0 = N3.frac (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524) (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P07LogH1 = N3.frac (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683) (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625) := rfl
  have hInt19 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70774841048294980443609 : Int) * (2168705724330268623254239829090353161315747297339725712083790223795664221689905468612596364075100683 : Int) * (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) = (51163267640000731280860313566284700260093822075674025068178493687547780791225678635695786264255535691720456484820892961649 : Int) * 3736441998885537116184025 * 6432013097457471923172433819727636736029660073153152411319036740438340639601297004851183009512890625 := rfl
  have hBridge23 : ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH1) = N3.frac (51163267640000731280860313566284700260093822075674025068178493687547780791225678635695786264255535691720456484820892961649) (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 + (51163267640000731280860313566284700260093822075674025068178493687547780791225678635695786264255535691720456484820892961649 : Int) * 1) * (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) = (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524 : Int) * 1 * 8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH1)) = N3.frac (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524) (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524 : Int) * 8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 = (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524 : Int) * 8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P07LogY ^ 2) * q11EdgeS004G014082P07LogH1)) = q11EdgeS004G014082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 0 5 q11EdgeS004G014082P07LogH1 q11EdgeS004G014082P07LogH0 q11EdgeS004G014082P07LogH1_exact hBridge32
theorem q11EdgeS004G014082P07LogP0_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P07LogP0 := by
  have hBridge1 : q11EdgeS004G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P07LogP1_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P07LogP1 := by
  have hBridge1 : q11EdgeS004G014082P07LogP1 = N3.frac (70774841048294980443609) (3736441998885537116184025) := rfl
  have hBridge2 : q11EdgeS004G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt4 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge8 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge10 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70774841048294980443609 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1 * 3736441998885537116184025 := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogP0 * (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70774841048294980443609 : Int) * 3736441998885537116184025 = (70774841048294980443609 : Int) * 3736441998885537116184025 := rfl
  have hBridge19 : (q11EdgeS004G014082P07LogP0 * (q11EdgeS004G014082P07LogY ^ 2)) = q11EdgeS004G014082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 0 q11EdgeS004G014082P07LogP0 q11EdgeS004G014082P07LogP1 q11EdgeS004G014082P07LogP0_exact hBridge19
theorem q11EdgeS004G014082P07LogP2_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P07LogP2 := by
  have hBridge1 : q11EdgeS004G014082P07LogP2 = N3.frac (5009078125411420126321478018386575762428944881) (13960998811035748148179768997503419391577665200625) := rfl
  have hBridge2 : q11EdgeS004G014082P07LogP1 = N3.frac (70774841048294980443609) (3736441998885537116184025) := rfl
  have hBridge3 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt4 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge8 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge10 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge9.trans hBridge8
  have hInt11 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13960998811035748148179768997503419391577665200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70774841048294980443609 : Int) * (70774841048294980443609 : Int) * (13960998811035748148179768997503419391577665200625 : Int) = (5009078125411420126321478018386575762428944881 : Int) * 3736441998885537116184025 * 3736441998885537116184025 := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogP1 * (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (5009078125411420126321478018386575762428944881) (13960998811035748148179768997503419391577665200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13960998811035748148179768997503419391577665200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13960998811035748148179768997503419391577665200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5009078125411420126321478018386575762428944881 : Int) * 13960998811035748148179768997503419391577665200625 = (5009078125411420126321478018386575762428944881 : Int) * 13960998811035748148179768997503419391577665200625 := rfl
  have hBridge19 : (q11EdgeS004G014082P07LogP1 * (q11EdgeS004G014082P07LogY ^ 2)) = q11EdgeS004G014082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 1 q11EdgeS004G014082P07LogP1 q11EdgeS004G014082P07LogP2 q11EdgeS004G014082P07LogP1_exact hBridge19
theorem q11EdgeS004G014082P07LogP3_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P07LogP3 := by
  have hBridge1 : q11EdgeS004G014082P07LogP3 = N3.frac (354516708124484649131856686544232901406126198723980052844339189715529) (52164462303945017886382814330452440203862566932320072934060103736045015625) := rfl
  have hBridge2 : q11EdgeS004G014082P07LogP2 = N3.frac (5009078125411420126321478018386575762428944881) (13960998811035748148179768997503419391577665200625) := rfl
  have hBridge3 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt4 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge8 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge10 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge9.trans hBridge8
  have hInt11 : (13960998811035748148179768997503419391577665200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52164462303945017886382814330452440203862566932320072934060103736045015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5009078125411420126321478018386575762428944881 : Int) * (70774841048294980443609 : Int) * (52164462303945017886382814330452440203862566932320072934060103736045015625 : Int) = (354516708124484649131856686544232901406126198723980052844339189715529 : Int) * 13960998811035748148179768997503419391577665200625 * 3736441998885537116184025 := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogP2 * (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (354516708124484649131856686544232901406126198723980052844339189715529) (52164462303945017886382814330452440203862566932320072934060103736045015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52164462303945017886382814330452440203862566932320072934060103736045015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52164462303945017886382814330452440203862566932320072934060103736045015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354516708124484649131856686544232901406126198723980052844339189715529 : Int) * 52164462303945017886382814330452440203862566932320072934060103736045015625 = (354516708124484649131856686544232901406126198723980052844339189715529 : Int) * 52164462303945017886382814330452440203862566932320072934060103736045015625 := rfl
  have hBridge19 : (q11EdgeS004G014082P07LogP2 * (q11EdgeS004G014082P07LogY ^ 2)) = q11EdgeS004G014082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 2 q11EdgeS004G014082P07LogP2 q11EdgeS004G014082P07LogP3 q11EdgeS004G014082P07LogP2_exact hBridge19
theorem q11EdgeS004G014082P07LogP4_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P07LogP4 := by
  have hBridge1 : q11EdgeS004G014082P07LogP4 = N3.frac (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161) (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625) := rfl
  have hBridge2 : q11EdgeS004G014082P07LogP3 = N3.frac (354516708124484649131856686544232901406126198723980052844339189715529) (52164462303945017886382814330452440203862566932320072934060103736045015625) := rfl
  have hBridge3 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt4 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge8 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge10 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge9.trans hBridge8
  have hInt11 : (52164462303945017886382814330452440203862566932320072934060103736045015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354516708124484649131856686544232901406126198723980052844339189715529 : Int) * (70774841048294980443609 : Int) * (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 : Int) = (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161 : Int) * 52164462303945017886382814330452440203862566932320072934060103736045015625 * 3736441998885537116184025 := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogP3 * (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161) (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161 : Int) * 194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 = (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161 : Int) * 194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 := rfl
  have hBridge19 : (q11EdgeS004G014082P07LogP3 * (q11EdgeS004G014082P07LogY ^ 2)) = q11EdgeS004G014082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 3 q11EdgeS004G014082P07LogP3 q11EdgeS004G014082P07LogP4 q11EdgeS004G014082P07LogP3_exact hBridge19
theorem q11EdgeS004G014082P07LogP5_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P07LogP5 := by
  have hBridge1 : q11EdgeS004G014082P07LogP5 = N3.frac (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049) (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625) := rfl
  have hBridge2 : q11EdgeS004G014082P07LogP4 = N3.frac (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161) (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625) := rfl
  have hBridge3 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt4 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge8 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge10 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge9.trans hBridge8
  have hInt11 : (194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25090863666475186735052571039479469820241068090575540931950582964447771748641142354936104161 : Int) * (70774841048294980443609 : Int) * (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 : Int) = (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049 : Int) * 194909487801741573429467691506898082909989699186459163979364749710252746654584757722763121500390625 * 3736441998885537116184025 := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogP4 * (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049) (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049 : Int) * 728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 = (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049 : Int) * 728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 := rfl
  have hBridge19 : (q11EdgeS004G014082P07LogP4 * (q11EdgeS004G014082P07LogY ^ 2)) = q11EdgeS004G014082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 4 q11EdgeS004G014082P07LogP4 q11EdgeS004G014082P07LogP5 q11EdgeS004G014082P07LogP4_exact hBridge19
theorem q11EdgeS004G014082P07LogP6_exact : (q11EdgeS004G014082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P07LogP6 := by
  have hBridge1 : q11EdgeS004G014082P07LogP6 = N3.frac (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841) (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625) := rfl
  have hBridge2 : q11EdgeS004G014082P07LogP5 = N3.frac (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049) (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625) := rfl
  have hBridge3 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hInt4 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge8 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge10 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge9.trans hBridge8
  have hInt11 : (728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1775801887759221141704333596047384528942036367412251614048098241555959600852380822149868912005953971664262010757049 : Int) * (70774841048294980443609 : Int) * (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 : Int) = (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841 : Int) * 728267996203695498249323604535230445693125580163270538719262704892992585416826138974995864014120646860013740370046884765625 * 3736441998885537116184025 := rfl
  have hBridge15 : (q11EdgeS004G014082P07LogP5 * (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841) (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841 : Int) * 2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 = (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841 : Int) * 2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 := rfl
  have hBridge19 : (q11EdgeS004G014082P07LogP5 * (q11EdgeS004G014082P07LogY ^ 2)) = q11EdgeS004G014082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07LogY ^ 2) 5 q11EdgeS004G014082P07LogP5 q11EdgeS004G014082P07LogP6 q11EdgeS004G014082P07LogP5_exact hBridge19
def q11EdgeS004G014082P07LogPositive : QI := ⟨((228770414677 : Rat) / 549755813888), ((57192603673 : Rat) / 137438953472)⟩
theorem q11EdgeS004G014082P07LogPositive_exact : logPos q11EdgeS004G014082P07LogArgument q11EdgeS004G014082P07LogK = q11EdgeS004G014082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P07LogArgument q11EdgeS004G014082P07LogK q11EdgeS004G014082P07LogDown q11EdgeS004G014082P07LogUp q11EdgeS004G014082P07LogY q11EdgeS004G014082P07LogH0 q11EdgeS004G014082P07LogP6 q11EdgeS004G014082P07LogPositive
    q11EdgeS004G014082P07LogDown_exact q11EdgeS004G014082P07LogUp_exact q11EdgeS004G014082P07LogY_exact q11EdgeS004G014082P07LogH0_exact q11EdgeS004G014082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P07LogDown = N3.frac (833476214629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082P07LogUp = N3.frac (416738107315) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G014082P07LogY = N3.frac (-266035413147) (1932987842405) := rfl
  have hBridge7 : q11EdgeS004G014082P07LogH0 = N3.frac (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524) (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875) := rfl
  have hBridge8 : q11EdgeS004G014082P07LogP6 = N3.frac (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841) (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (833476214629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833476214628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1932987842405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1932987842404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-266035413147 : Int) * 1 < (0 : Int) * 1932987842405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266035413146 rfl
  have hBridge16 : q11EdgeS004G014082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082P07LogY) = N3.frac (266035413147) (1932987842405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-266035413147) (1932987842405))
  have hInt18 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-266035413147 : Int) * (8062111225880651212023419963453819602884475203871649950980068247510466220376313207360650290419582651151871600555336625383524 : Int) * (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) = (-2144807090814225684104056823817324539108578833774271448669544753788703135144400033932863281442359206578501736696035133769566574666790028 : Int) * 1932987842405 * 8010947958240650480742559649887534902624381381795975925911889753822918439585087528724954504155327115460151144070515732421875 := rfl
  have hBridge22 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0) = N3.frac (-2144807090814225684104056823817324539108578833774271448669544753788703135144400033932863281442359206578501736696035133769566574666790028) (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2144807090814225684104056823817324539108578833774271448669544753788703135144400033932863281442359206578501736696035133769566574666790028 : Int) * (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) = (-4289614181628451368208113647634649078217157667548542897339089507577406270288800067865726562884718413157003473392070267539133149333580056 : Int) * 1 * 15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) = N3.frac (-4289614181628451368208113647634649078217157667548542897339089507577406270288800067865726562884718413157003473392070267539133149333580056) (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5259913386969412027675402577970152259207887691344448745717712777944670473785309798396403730027877060091275837412544375425049670864856132478245553116993408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (266035413147 : Int) * (125682096339421040029018208752380156886486759206368960459142673765304783222993767801477647750699663638887154322165768544492072643943749841 : Int) * (5259913386969412027675402577970152259207887691344448745717712777944670473785309798396403730027877060091275837412544375425049670864856132478245553116993408203125 : Int) = (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * 1932987842405 * 2721131127459700763629647169141452445672236903209240567959025139032025682279143583497692055691321713722548361147380816873425756410483776406494140625 := rfl
  have hBridge32 : ((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) = N3.frac (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627) (5259913386969412027675402577970152259207887691344448745717712777944670473785309798396403730027877060091275837412544375425049670864856132478245553116993408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1932987842405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-266035413147 : Int) * (-266035413147 : Int) * (3736441998885537116184025 : Int) = (70774841048294980443609 : Int) * 1932987842405 * 1932987842405 := rfl
  have hBridge37 : (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) = N3.frac (70774841048294980443609) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082P07LogY ^ 2) = (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogY) := pow_two q11EdgeS004G014082P07LogY
  have hBridge39 : (q11EdgeS004G014082P07LogY ^ 2) = N3.frac (70774841048294980443609) (3736441998885537116184025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3736441998885537116184025 - (70774841048294980443609 : Int) * 1) * (3736441998885537116184025 : Int) = (3665667157837242135740416 : Int) * 1 * 3736441998885537116184025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2)) = N3.frac (3665667157837242135740416) (3736441998885537116184025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5259913386969412027675402577970152259207887691344448745717712777944670473785309798396403730027877060091275837412544375425049670864856132478245553116993408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3736441998885537116184025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5160281294727221384512246247932688410958774875409604368024826453414496160791733095619689478373383135314645099394975023979049873809153275951731389235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3665667157837242135740416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * 3736441998885537116184025 * (5160281294727221384512246247932688410958774875409604368024826453414496160791733095619689478373383135314645099394975023979049873809153275951731389235200000000000 : Int) = (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * 5259913386969412027675402577970152259207887691344448745717712777944670473785309798396403730027877060091275837412544375425049670864856132478245553116993408203125 * (3665667157837242135740416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))) = N3.frac (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627) (5160281294727221384512246247932688410958774875409604368024826453414496160791733095619689478373383135314645099394975023979049873809153275951731389235200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5160281294727221384512246247932688410958774875409604368024826453414496160791733095619689478373383135314645099394975023979049873809153275951731389235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * (2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 : Int) = (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * 1 * 5160281294727221384512246247932688410958774875409604368024826453414496160791733095619689478373383135314645099394975023979049873809153275951731389235200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2)))) = N3.frac (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627) (2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G014082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G014082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((416738107315 : Int) * 1099511627776 - (833476214629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G014082P07LogUp - q11EdgeS004G014082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (833476214629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (833476214629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (833476214629 : Int) = (1 : Int) * 1099511627776 * (833476214629 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082P07LogUp - q11EdgeS004G014082P07LogDown) / q11EdgeS004G014082P07LogDown) = N3.frac (1) (833476214629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5676309424199943522963470872725957252054652362950564804827309098755945776870906405181658426210721448846109609334472526376954861190068603546904528158720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4289614181628451368208113647634649078217157667548542897339089507577406270288800067865726562884718413157003473392070267539133149333580056 : Int) * 2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 - (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * 15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375) * (5676309424199943522963470872725957252054652362950564804827309098755945776870906405181658426210721448846109609334472526376954861190068603546904528158720000000000 : Int) = (-1572429782612388224148763403321654175290536656662461582075857277234091627302850902867647709137919587790921616487714481615463945782183294045315006173616628305509 : Int) * 15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 * 2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) = N3.frac (-1572429782612388224148763403321654175290536656662461582075857277234091627302850902867647709137919587790921616487714481615463945782183294045315006173616628305509) (5676309424199943522963470872725957252054652362950564804827309098755945776870906405181658426210721448846109609334472526376954861190068603546904528158720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5676309424199943522963470872725957252054652362950564804827309098755945776870906405181658426210721448846109609334472526376954861190068603546904528158720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1572429782612388224148763403321654175290536656662461582075857277234091627302850902867647709137919587790921616487714481615463945782183294045315006173616628305509 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5676309424199943522963470872725957252054652362950564804827309098755945776870906405181658426210721448846109609334472526376954861190068603546904528158720000000000) * (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 : Int) = (115336332556525840909809675720712292450610253630191224031453447669476147691529519713203630167381395009767636606948740705355768723907904601419683315886684169750188461263 : Int) * 5676309424199943522963470872725957252054652362950564804827309098755945776870906405181658426210721448846109609334472526376954861190068603546904528158720000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogK : Rat) * L2.lo)) = N3.frac (115336332556525840909809675720712292450610253630191224031453447669476147691529519713203630167381395009767636606948740705355768723907904601419683315886684169750188461263) (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4289614181628451368208113647634649078217157667548542897339089507577406270288800067865726562884718413157003473392070267539133149333580056 : Int) * 2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 + (33435888424838932726904284034225346456901182166811472229464928028571096119104421247272291896443120274485277515408516974554725397097912116378850559627 : Int) * 15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375) * (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 : Int) = (-7862148912326351575397360496616376627699725661260481902709433997122229719885690399717941278249607517232859436399896302738332355470712511490420964307748429215751 : Int) * 15485065009418335012534286379893118292328034739345656048939745907378389714973867685563123267668992367900309878732058514789768461474609375 * 2580140647363610692256123123966344205479387437704802184012413226707248080395866547809844739186691567657322549697487511989524936904576637975865694617600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) = N3.frac (-7862148912326351575397360496616376627699725661260481902709433997122229719885690399717941278249607517232859436399896302738332355470712511490420964307748429215751) (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (833476214629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7862148912326351575397360496616376627699725661260481902709433997122229719885690399717941278249607517232859436399896302738332355470712511490420964307748429215751 : Int) * 833476214629 + (1 : Int) * 28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000) * (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 : Int) = (-7862148912292299557327915028015234094538592003639485664931799960811260998402559504909388050369095606434392888496712722006213357829608952907408774509348429215751 : Int) * 28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 * 833476214629 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogUp - q11EdgeS004G014082P07LogDown) / q11EdgeS004G014082P07LogDown)) = N3.frac (-7862148912292299557327915028015234094538592003639485664931799960811260998402559504909388050369095606434392888496712722006213357829608952907408774509348429215751) (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7862148912292299557327915028015234094538592003639485664931799960811260998402559504909388050369095606434392888496712722006213357829608952907408774509348429215751 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000) * (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 : Int) = (115336332564041871802820257124169680141322252009453450903599538364534252790512249741744940950631950327600873775629534585388355824767083116566666037221499163202615440177 : Int) * 28381547120999717614817354363629786260273261814752824024136545493779728884354532025908292131053607244230548046672362631884774305950343017734522640793600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogUp - q11EdgeS004G014082P07LogDown) / q11EdgeS004G014082P07LogDown)) + ((q11EdgeS004G014082P07LogK : Rat) * L2.hi)) = N3.frac (115336332564041871802820257124169680141322252009453450903599538364534252790512249741744940950631950327600873775629534585388355824767083116566666037221499163202615440177) (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (457540829354 : Int) * 277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 ≤ (115336332556525840909809675720712292450610253630191224031453447669476147691529519713203630167381395009767636606948740705355768723907904601419683315886684169750188461263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42898418166355659135827660394771274261337977298945647532478149190874348361470913332204502167536989992203271718780263495168158065621998157524883189240814326053850841088 rfl
  have hInt115 : (115336332556525840909809675720712292450610253630191224031453447669476147691529519713203630167381395009767636606948740705355768723907904601419683315886684169750188461263 : Int) * 1099511627776 < ((457540829354 : Int)+1) * 277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234265127937157208196373065812550857186643095110749899578230302896818316524803813483306163174783393252235674049504527831831591015924320375038814474759185673946149158911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogK : Rat) * L2.lo))) = N3.frac (457540829354) 1099511627776 := root129_rdn_cert (457540829354 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((457540829384 : Int)-1) * 277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 < (115336332564041871802820257124169680141322252009453450903599538364534252790512249741744940950631950327600873775629534585388355824767083116566666037221499163202615440177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269118942753249766609593534449884436666371747561731995920197414932374162053315393834914801207001516555159010021090022202351492040204404542966287883929583929564019556351 rfl
  have hInt119 : (115336332564041871802820257124169680141322252009453450903599538364534252790512249741744940950631950327600873775629534585388355824767083116566666037221499163202615440177 : Int) * 1099511627776 ≤ (457540829384 : Int) * 277163546103512867332200726207322131447981072409695547110708452087692664886274726815510665342320383244438945768284791326999749081546318532563697664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8044603350263100722607191757437694781609324847963551190511037155318502832959332980595864135318866689279935747194769124648257041341913989597409780070416070435980443648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogUp - q11EdgeS004G014082P07LogDown) / q11EdgeS004G014082P07LogDown)) + ((q11EdgeS004G014082P07LogK : Rat) * L2.hi))) = N3.frac (457540829384) 1099511627776 := root129_rup_cert (457540829384 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082P07LogPositive.lo = N3.frac (228770414677) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G014082P07LogPositive.hi = N3.frac (57192603673) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (457540829354 : Int) * 549755813888 = (228770414677 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogK : Rat) * L2.lo))) = q11EdgeS004G014082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (457540829384 : Int) * 137438953472 = (57192603673 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082P07LogY * q11EdgeS004G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P07LogY) * q11EdgeS004G014082P07LogP6) / ((1 : Rat) - (q11EdgeS004G014082P07LogY ^ 2))))) + ((q11EdgeS004G014082P07LogUp - q11EdgeS004G014082P07LogDown) / q11EdgeS004G014082P07LogDown)) + ((q11EdgeS004G014082P07LogK : Rat) * L2.hi))) = q11EdgeS004G014082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082P07LogValue : QI := ⟨((228770414677 : Rat) / 549755813888), ((57192603673 : Rat) / 137438953472)⟩
theorem q11EdgeS004G014082P07LogValue_exact : logI q11EdgeS004G014082P07LogArgument = q11EdgeS004G014082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P07LogArgument q11EdgeS004G014082P07LogK q11EdgeS004G014082P07LogPositive q11EdgeS004G014082P07LogValue q11EdgeS004G014082P07LogK_exact q11EdgeS004G014082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P07LogArgument = N3.frac (743845522932090109549634412982788626216329) (490635957798052531127471799932918625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (490635957798052531127471799932918625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490635957798052531127471799932918625390624 rfl
  have hInt7 : (0 : Int) * 490635957798052531127471799932918625390625 < (743845522932090109549634412982788626216329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743845522932090109549634412982788626216328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P07LogPositive.lo = N3.frac (228770414677) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G014082P07LogPositive.hi = N3.frac (57192603673) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G014082P07LogValue.lo = N3.frac (228770414677) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G014082P07LogValue.hi = N3.frac (57192603673) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (228770414677 : Int) * 549755813888 = (228770414677 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G014082P07LogPositive.lo = q11EdgeS004G014082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57192603673 : Int) * 137438953472 = (57192603673 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G014082P07LogPositive.hi = q11EdgeS004G014082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P07AtanMagnitude : Rat := ((704655921128878671427 : Rat) / 497298256331250000000)
def q11EdgeS004G014082P07AtanReduced : Rat := ((497298256331250000000 : Rat) / 704655921128878671427)
def q11EdgeS004G014082P07AtanRatio : Rat := ((-124774738061636014281 : Rat) / 4310518453509264685708)
def q11EdgeS004G014082P07AtanDown : Rat := ((-3978386731 : Rat) / 137438953472)
def q11EdgeS004G014082P07AtanUp : Rat := ((-31827093847 : Rat) / 1099511627776)
def q11EdgeS004G014082P07AtanIndex : Nat := 3
theorem q11EdgeS004G014082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P07AtanArgument = q11EdgeS004G014082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P07AtanArgument = N3.frac (704655921128878671427) (497298256331250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (497298256331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497298256331249999999 rfl
  have hInt5 : (0 : Int) * 497298256331250000000 ≤ (704655921128878671427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704655921128878671427 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P07AtanMagnitude = N3.frac (704655921128878671427) (497298256331250000000) := rfl
  have hInt8 : (497298256331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (497298256331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (704655921128878671427 : Int) * 497298256331250000000 = (704655921128878671427 : Int) * 497298256331250000000 := rfl
  have hBridge11 : q11EdgeS004G014082P07AtanArgument = q11EdgeS004G014082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P07AtanMagnitude = q11EdgeS004G014082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P07AtanMagnitude = N3.frac (704655921128878671427) (497298256331250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (497298256331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497298256331249999999 rfl
  have hInt5 : (1 : Int) * 497298256331250000000 < (704655921128878671427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207357664797628671426 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (497298256331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 497298256331250000000 * (704655921128878671427 : Int) = (497298256331250000000 : Int) * 1 * (704655921128878671427 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P07AtanMagnitude) = N3.frac (497298256331250000000) (704655921128878671427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P07AtanReduced = N3.frac (497298256331250000000) (704655921128878671427) := rfl
  have hInt14 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (497298256331250000000 : Int) * 704655921128878671427 = (497298256331250000000 : Int) * 704655921128878671427 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P07AtanMagnitude) = q11EdgeS004G014082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P07AtanIndex_exact : atIdx q11EdgeS004G014082P07AtanReduced = q11EdgeS004G014082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P07AtanReduced = N3.frac (497298256331250000000) (704655921128878671427) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (704655921128878671427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704655921128878671426 rfl
  have hInt12 : (1 : Int) * 704655921128878671427 ≤ (497298256331250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3273730129521121328573 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (704655921128878671427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704655921128878671426 rfl
  have hInt24 : (3 : Int) * 704655921128878671427 ≤ (497298256331250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1864418287263363985719 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (704655921128878671427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704655921128878671426 rfl
  have hInt36 : (5 : Int) * 704655921128878671427 ≤ (497298256331250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455106445005606642865 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G014082P07AtanIndex]
theorem q11EdgeS004G014082P07AtanRatio_exact : (q11EdgeS004G014082P07AtanReduced - (q11EdgeS004G014082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P07AtanReduced * ((q11EdgeS004G014082P07AtanIndex : Rat) / 4)) = q11EdgeS004G014082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P07AtanReduced = N3.frac (497298256331250000000) (704655921128878671427) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G014082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G014082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2818623684515514685708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((497298256331250000000 : Int) * 4 - (3 : Int) * 704655921128878671427) * (2818623684515514685708 : Int) = (-124774738061636014281 : Int) * 704655921128878671427 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082P07AtanReduced - ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-124774738061636014281) (2818623684515514685708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (497298256331250000000 : Int) * (3 : Int) * (704655921128878671427 : Int) = (372973692248437500000 : Int) * 704655921128878671427 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082P07AtanReduced * ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (372973692248437500000) (704655921128878671427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 704655921128878671427 + (372973692248437500000 : Int) * 1) * (704655921128878671427 : Int) = (1077629613377316171427 : Int) * 1 * 704655921128878671427 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P07AtanReduced * ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1077629613377316171427) (704655921128878671427) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2818623684515514685708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (704655921128878671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4310518453509264685708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1077629613377316171427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-124774738061636014281 : Int) * 704655921128878671427 * (4310518453509264685708 : Int) = (-124774738061636014281 : Int) * 2818623684515514685708 * (1077629613377316171427 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P07AtanReduced - ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P07AtanReduced * ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-124774738061636014281) (4310518453509264685708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P07AtanRatio = N3.frac (-124774738061636014281) (4310518453509264685708) := rfl
  have hInt35 : (4310518453509264685708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4310518453509264685708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-124774738061636014281 : Int) * 4310518453509264685708 = (-124774738061636014281 : Int) * 4310518453509264685708 := rfl
  have hBridge38 : ((q11EdgeS004G014082P07AtanReduced - ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P07AtanReduced * ((q11EdgeS004G014082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P07AtanDown_exact : rdn q11EdgeS004G014082P07AtanRatio = q11EdgeS004G014082P07AtanDown := by
  have hBridge1 : q11EdgeS004G014082P07AtanRatio = N3.frac (-124774738061636014281) (4310518453509264685708) := rfl
  have hInt2 : 0 < (4310518453509264685708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-31827093848 : Int) * 4310518453509264685708 ≤ (-124774738061636014281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1901755009773648055328 rfl
  have hInt4 : (-124774738061636014281 : Int) * 1099511627776 < ((-31827093848 : Int)+1) * 4310518453509264685708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2408763443735616630379 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P07AtanRatio) = N3.frac (-31827093848) 1099511627776 := root129_rdn_cert (-31827093848 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31827093848 : Int) * 137438953472 = (-3978386731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P07AtanRatio) = q11EdgeS004G014082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P07AtanUp_exact : rup q11EdgeS004G014082P07AtanRatio = q11EdgeS004G014082P07AtanUp := by
  have hBridge1 : q11EdgeS004G014082P07AtanRatio = N3.frac (-124774738061636014281) (4310518453509264685708) := rfl
  have hInt2 : 0 < (4310518453509264685708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-31827093847 : Int)-1) * 4310518453509264685708 < (-124774738061636014281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1901755009773648055327 rfl
  have hInt4 : (-124774738061636014281 : Int) * 1099511627776 ≤ (-31827093847 : Int) * 4310518453509264685708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2408763443735616630380 rfl
  have hBridge5 : (rup q11EdgeS004G014082P07AtanRatio) = N3.frac (-31827093847) 1099511627776 := root129_rup_cert (-31827093847 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P07AtanUp = N3.frac (-31827093847) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31827093847 : Int) * 1099511627776 = (-31827093847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P07AtanRatio) = q11EdgeS004G014082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P07AtanH0 : Rat := ((757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527 : Rat) / (315 * 2 ^ 370))
def q11EdgeS004G014082P07AtanH1 : Rat := ((13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953 : Rat) / (315 * 2 ^ 296))
def q11EdgeS004G014082P07AtanH2 : Rat := ((424365189703915212040105276468704125723770170042124775566631280572807 : Rat) / (315 * 2 ^ 222))
def q11EdgeS004G014082P07AtanH3 : Rat := ((3209215924119604902666059779847809443100086029 : Rat) / (63 * 2 ^ 148))
def q11EdgeS004G014082P07AtanH4 : Rat := ((18876516108857437964125 : Rat) / (9 * 2 ^ 74))
def q11EdgeS004G014082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P07AtanP1 : Rat := ((15827560981396866361 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G014082P07AtanP2 : Rat := ((250511686619836535421227623190493382321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G014082P07AtanP3 : Rat := ((3964988996528044190088033644156693997130865135337317003881 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G014082P07AtanP4 : Rat := ((62756105133115187449738234793437158740947443027270073770897834674094675347041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G014082P07AtanP5 : Rat := ((993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G014082P07AtanP6 : Rat := ((15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G014082P07AtanH6_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 6 0 = q11EdgeS004G014082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P07AtanH5_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 5 1 = q11EdgeS004G014082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15827560981396866361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH6)) = q11EdgeS004G014082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P07AtanDown ^ 2) 5 0 q11EdgeS004G014082P07AtanH6 q11EdgeS004G014082P07AtanH5 q11EdgeS004G014082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad8f628c627385e5 : q11EdgeS004G014082P07AtanH4 = N3.frac (18876516108857437964125) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanH4_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 4 2 = q11EdgeS004G014082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH4 = N3.frac (18876516108857437964125) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ad8f628c627385e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15827560981396866361 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-1438869180126987851 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH5) = N3.frac (-1438869180126987851) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-1438869180126987851 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18876516108857437964125 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH5)) = N3.frac (18876516108857437964125) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18876516108857437964125 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18876516108857437964125 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH5)) = q11EdgeS004G014082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P07AtanDown ^ 2) 4 1 q11EdgeS004G014082P07AtanH5 q11EdgeS004G014082P07AtanH4 q11EdgeS004G014082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ec6934bdf958588 : q11EdgeS004G014082P07AtanH3 = N3.frac (3209215924119604902666059779847809443100086029) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanH3_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 3 3 = q11EdgeS004G014082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH3 = N3.frac (3209215924119604902666059779847809443100086029) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9ec6934bdf958588
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P07AtanH4 = N3.frac (18876516108857437964125) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ad8f628c627385e5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15827560981396866361 : Int) * (18876516108857437964125 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-298769209829261387869093059079230537299125 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH4) = N3.frac (-298769209829261387869093059079230537299125) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-298769209829261387869093059079230537299125 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3209215924119604902666059779847809443100086029 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH4)) = N3.frac (3209215924119604902666059779847809443100086029) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3209215924119604902666059779847809443100086029 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3209215924119604902666059779847809443100086029 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH4)) = q11EdgeS004G014082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P07AtanDown ^ 2) 3 2 q11EdgeS004G014082P07AtanH4 q11EdgeS004G014082P07AtanH3 q11EdgeS004G014082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bed068b69f11a6d4 : q11EdgeS004G014082P07AtanH2 = N3.frac (424365189703915212040105276468704125723770170042124775566631280572807) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanH2_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 2 4 = q11EdgeS004G014082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH2 = N3.frac (424365189703915212040105276468704125723770170042124775566631280572807) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bed068b69f11a6d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P07AtanH3 = N3.frac (3209215924119604902666059779847809443100086029) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9ec6934bdf958588
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15827560981396866361 : Int) * (3209215924119604902666059779847809443100086029 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-50794060741472945180042230371011477202970922577848202150116170469 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH3) = N3.frac (-50794060741472945180042230371011477202970922577848202150116170469) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-50794060741472945180042230371011477202970922577848202150116170469 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424365189703915212040105276468704125723770170042124775566631280572807 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH3)) = N3.frac (424365189703915212040105276468704125723770170042124775566631280572807) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424365189703915212040105276468704125723770170042124775566631280572807 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424365189703915212040105276468704125723770170042124775566631280572807 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH3)) = q11EdgeS004G014082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P07AtanDown ^ 2) 2 3 q11EdgeS004G014082P07AtanH3 q11EdgeS004G014082P07AtanH2 q11EdgeS004G014082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4efbdde883d8f9bf : q11EdgeS004G014082P07AtanH1 = N3.frac (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanH1_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 1 5 = q11EdgeS004G014082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH1 = N3.frac (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4efbdde883d8f9bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P07AtanH2 = N3.frac (424365189703915212040105276468704125723770170042124775566631280572807) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bed068b69f11a6d4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15827560981396866361 : Int) * (424365189703915212040105276468704125723770170042124775566631280572807 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-6716665918420767621591179178623178855068296664332148382676764698395294072193366909645327 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH2) = N3.frac (-6716665918420767621591179178623178855068296664332148382676764698395294072193366909645327) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-6716665918420767621591179178623178855068296664332148382676764698395294072193366909645327 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH2)) = N3.frac (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH2)) = q11EdgeS004G014082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P07AtanDown ^ 2) 1 4 q11EdgeS004G014082P07AtanH2 q11EdgeS004G014082P07AtanH1 q11EdgeS004G014082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf0b6e0dbbbcf212 : q11EdgeS004G014082P07AtanH0 = N3.frac (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanH0_exact : hsum (-q11EdgeS004G014082P07AtanDown ^ 2) 0 6 = q11EdgeS004G014082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge8 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (-15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P07AtanH0 = N3.frac (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bf0b6e0dbbbcf212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P07AtanH1 = N3.frac (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4efbdde883d8f9bf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15827560981396866361 : Int) * (13361331928776644173515083651007921003045193036768374496416994934189731985624703767418899953 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-211477295895397347565535029564578775616914587079022038193329957311934285144608527675583260473924063079970181033 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH1) = N3.frac (-211477295895397347565535029564578775616914587079022038193329957311934285144608527675583260473924063079970181033) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-211477295895397347565535029564578775616914587079022038193329957311934285144608527675583260473924063079970181033 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH1)) = N3.frac (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P07AtanDown ^ 2)) * q11EdgeS004G014082P07AtanH1)) = q11EdgeS004G014082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P07AtanDown ^ 2) 0 5 q11EdgeS004G014082P07AtanH1 q11EdgeS004G014082P07AtanH0 q11EdgeS004G014082P07AtanH1_exact hBridge33
theorem q11EdgeS004G014082P07AtanP0_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0caed6776ca9438 : q11EdgeS004G014082P07AtanP1 = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanP1_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP1 = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f0caed6776ca9438
  have hBridge2 : q11EdgeS004G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge10 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15827560981396866361 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07AtanP0 * (q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15827560981396866361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (15827560981396866361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P07AtanP0 * (q11EdgeS004G014082P07AtanDown ^ 2)) = q11EdgeS004G014082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07AtanDown ^ 2) 0 q11EdgeS004G014082P07AtanP0 q11EdgeS004G014082P07AtanP1 q11EdgeS004G014082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d5470dab99eade7a : q11EdgeS004G014082P07AtanP2 = N3.frac (250511686619836535421227623190493382321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanP2_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP2 = N3.frac (250511686619836535421227623190493382321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d5470dab99eade7a
  have hBridge2 : q11EdgeS004G014082P07AtanP1 = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f0caed6776ca9438
  have hBridge3 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge10 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15827560981396866361 : Int) * (15827560981396866361 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (250511686619836535421227623190493382321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07AtanP1 * (q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (250511686619836535421227623190493382321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250511686619836535421227623190493382321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (250511686619836535421227623190493382321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P07AtanP1 * (q11EdgeS004G014082P07AtanDown ^ 2)) = q11EdgeS004G014082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07AtanDown ^ 2) 1 q11EdgeS004G014082P07AtanP1 q11EdgeS004G014082P07AtanP2 q11EdgeS004G014082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d16c071ff25f4a3 : q11EdgeS004G014082P07AtanP3 = N3.frac (3964988996528044190088033644156693997130865135337317003881) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanP3_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP3 = N3.frac (3964988996528044190088033644156693997130865135337317003881) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0d16c071ff25f4a3
  have hBridge2 : q11EdgeS004G014082P07AtanP2 = N3.frac (250511686619836535421227623190493382321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d5470dab99eade7a
  have hBridge3 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge10 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250511686619836535421227623190493382321 : Int) * (15827560981396866361 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3964988996528044190088033644156693997130865135337317003881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07AtanP2 * (q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (3964988996528044190088033644156693997130865135337317003881) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3964988996528044190088033644156693997130865135337317003881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3964988996528044190088033644156693997130865135337317003881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P07AtanP2 * (q11EdgeS004G014082P07AtanDown ^ 2)) = q11EdgeS004G014082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07AtanDown ^ 2) 2 q11EdgeS004G014082P07AtanP2 q11EdgeS004G014082P07AtanP3 q11EdgeS004G014082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_837c5425d13f11c5 : q11EdgeS004G014082P07AtanP4 = N3.frac (62756105133115187449738234793437158740947443027270073770897834674094675347041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanP4_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP4 = N3.frac (62756105133115187449738234793437158740947443027270073770897834674094675347041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_837c5425d13f11c5
  have hBridge2 : q11EdgeS004G014082P07AtanP3 = N3.frac (3964988996528044190088033644156693997130865135337317003881) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0d16c071ff25f4a3
  have hBridge3 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge10 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3964988996528044190088033644156693997130865135337317003881 : Int) * (15827560981396866361 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (62756105133115187449738234793437158740947443027270073770897834674094675347041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07AtanP3 * (q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (62756105133115187449738234793437158740947443027270073770897834674094675347041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62756105133115187449738234793437158740947443027270073770897834674094675347041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (62756105133115187449738234793437158740947443027270073770897834674094675347041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P07AtanP3 * (q11EdgeS004G014082P07AtanDown ^ 2)) = q11EdgeS004G014082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07AtanDown ^ 2) 3 q11EdgeS004G014082P07AtanP3 q11EdgeS004G014082P07AtanP4 q11EdgeS004G014082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48394912ea371401 : q11EdgeS004G014082P07AtanP5 = N3.frac (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanP5_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP5 = N3.frac (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48394912ea371401
  have hBridge2 : q11EdgeS004G014082P07AtanP4 = N3.frac (62756105133115187449738234793437158740947443027270073770897834674094675347041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_837c5425d13f11c5
  have hBridge3 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge10 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62756105133115187449738234793437158740947443027270073770897834674094675347041 : Int) * (15827560981396866361 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07AtanP4 * (q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P07AtanP4 * (q11EdgeS004G014082P07AtanDown ^ 2)) = q11EdgeS004G014082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07AtanDown ^ 2) 4 q11EdgeS004G014082P07AtanP4 q11EdgeS004G014082P07AtanP5 q11EdgeS004G014082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af8cd19db202d89b : q11EdgeS004G014082P07AtanP6 = N3.frac (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanP6_exact : (q11EdgeS004G014082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P07AtanP6 = N3.frac (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_af8cd19db202d89b
  have hBridge2 : q11EdgeS004G014082P07AtanP5 = N3.frac (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48394912ea371401
  have hBridge3 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978386731 : Int) * (-3978386731 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15827560981396866361 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P07AtanDown ^ 2) = (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanDown) := pow_two q11EdgeS004G014082P07AtanDown
  have hBridge10 : (q11EdgeS004G014082P07AtanDown ^ 2) = N3.frac (15827560981396866361) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (993276080949333538932690628717433052208757828101839491971741599366747506372576340181677573787801 : Int) * (15827560981396866361 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P07AtanP5 * (q11EdgeS004G014082P07AtanDown ^ 2)) = N3.frac (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P07AtanP5 * (q11EdgeS004G014082P07AtanDown ^ 2)) = q11EdgeS004G014082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P07AtanDown ^ 2) 5 q11EdgeS004G014082P07AtanP5 q11EdgeS004G014082P07AtanP6 q11EdgeS004G014082P07AtanP5_exact hBridge19
def q11EdgeS004G014082P07AtanSeries : QI := ⟨((-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169 : Rat) / (4095 * 2 ^ 481)), ((-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS004G014082P07AtanShifted : QI := ⟨((1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263 : Rat) / (390529632568359375 * 2 ^ 481)), ((1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS004G014082P07AtanPositive : QI := ⟨((2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263 : Rat) / (390529632568359375 * 2 ^ 481)), ((2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS004G014082P07AtanValue : QI := ⟨((65711880221 : Rat) / 68719476736), ((525695041769 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1ba8c2382fdc3f37 : q11EdgeS004G014082P07AtanSeries.lo = N3.frac (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39f4393d154ebac8 : q11EdgeS004G014082P07AtanSeries.hi = N3.frac (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanSeries_exact : atser q11EdgeS004G014082P07AtanRatio = q11EdgeS004G014082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P07AtanRatio q11EdgeS004G014082P07AtanDown q11EdgeS004G014082P07AtanUp q11EdgeS004G014082P07AtanH0 q11EdgeS004G014082P07AtanP6 q11EdgeS004G014082P07AtanSeries
    q11EdgeS004G014082P07AtanDown_exact q11EdgeS004G014082P07AtanUp_exact q11EdgeS004G014082P07AtanH0_exact q11EdgeS004G014082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P07AtanDown = N3.frac (-3978386731) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G014082P07AtanUp = N3.frac (-31827093847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P07AtanH0 = N3.frac (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bf0b6e0dbbbcf212
  have hBridge7 : q11EdgeS004G014082P07AtanP6 = N3.frac (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_af8cd19db202d89b
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3978386731 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386730 rfl
  have hBridge11 : q11EdgeS004G014082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-3978386731 : Int) * (757334418203632248640465326270803972774683248388788635457150445820117408855823490995975165658517068786900975677527 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (-3012969200310935393994920043701352237988885088117933836466323452721489512254110068656485573461371183598821108246427151694237 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanH0) = N3.frac (-3012969200310935393994920043701352237988885088117933836466323452721489512254110068656485573461371183598821108246427151694237) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082P07AtanDown) = N3.frac (3978386731) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3978386731) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3978386731 : Int) * (15721137742588466822480402007403870205376961019234192769025840669336580944114639117563211100329147938977254569062161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) = N3.frac (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) / (13 : Rat)) = N3.frac (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-3012969200310935393994920043701352237988885088117933836466323452721489512254110068656485573461371183598821108246427151694237 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanH0) - (((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) / (13 : Rat))) = N3.frac (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-3012969200310935393994920043701352237988885088117933836466323452721489512254110068656485573461371183598821108246427151694237 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (62544765791337250000189763853801320983117946572025548293788552315008812200973132808167028095301391892963107288366024436585691 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-739873927804279815370411493691812133861409920419416053666187711771255326264760851660895463634456799786945987804247781296088789699613700206942344839 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanH0) + (((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) / (13 : Rat))) = N3.frac (-739873927804279815370411493691812133861409920419416053666187711771255326264760851660895463634456799786945987804247781296088789699613700206942344839) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31827093847 : Int) * 137438953472 - (-3978386731 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G014082P07AtanUp - q11EdgeS004G014082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-739873927804279815370411493691812133861409920419416053666187711771255326264760851660895463634456799786945987804247781296088789699613700206942344839 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanH0) + (((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P07AtanUp - q11EdgeS004G014082P07AtanDown)) = N3.frac (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082P07AtanSeries.lo = N3.frac (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1ba8c2382fdc3f37
  have hBridge53 : q11EdgeS004G014082P07AtanSeries.hi = N3.frac (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39f4393d154ebac8
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanH0) - (((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) / (13 : Rat))) = q11EdgeS004G014082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082P07AtanDown * q11EdgeS004G014082P07AtanH0) + (((-q11EdgeS004G014082P07AtanDown) * q11EdgeS004G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P07AtanUp - q11EdgeS004G014082P07AtanDown)) = q11EdgeS004G014082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_15940e755b3ee717 : q11EdgeS004G014082P07AtanShifted.lo = N3.frac (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3edc0d9c7a68b556 : q11EdgeS004G014082P07AtanShifted.hi = N3.frac (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanShifted_exact : atanS q11EdgeS004G014082P07AtanReduced = q11EdgeS004G014082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P07AtanReduced q11EdgeS004G014082P07AtanRatio q11EdgeS004G014082P07AtanIndex q11EdgeS004G014082P07AtanSeries q11EdgeS004G014082P07AtanShifted
    q11EdgeS004G014082P07AtanIndex_exact q11EdgeS004G014082P07AtanRatio_exact q11EdgeS004G014082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P07AtanSeries.lo = N3.frac (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1ba8c2382fdc3f37
  have hBridge9 : q11EdgeS004G014082P07AtanSeries.hi = N3.frac (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_39f4393d154ebac8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-739873927804279815409814696140354601361529471647310885885552018111631421689847639619351015321069873456091215504287658188655547291284295601991330169 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G014082P07AtanSeries.lo) = N3.frac (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-739873927781026654620485632623066188601242900355524167947323903514593589033161493185705116009294672031689254984159324061888320960255698693901899399 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G014082P07AtanSeries.hi) = N3.frac (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P07AtanShifted.lo = N3.frac (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15940e755b3ee717
  have hBridge21 : q11EdgeS004G014082P07AtanShifted.hi = N3.frac (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3edc0d9c7a68b556
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G014082P07AtanSeries.lo) = q11EdgeS004G014082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G014082P07AtanSeries.hi) = q11EdgeS004G014082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_06fdd84c40023c21 : q11EdgeS004G014082P07AtanPositive.lo = N3.frac (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35575f7d5b9b2ebe : q11EdgeS004G014082P07AtanPositive.hi = N3.frac (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P07AtanPositive_exact : atanP q11EdgeS004G014082P07AtanMagnitude = q11EdgeS004G014082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P07AtanMagnitude q11EdgeS004G014082P07AtanReduced q11EdgeS004G014082P07AtanShifted q11EdgeS004G014082P07AtanPositive
    q11EdgeS004G014082P07AtanReduced_exact q11EdgeS004G014082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P07AtanMagnitude = N3.frac (704655921128878671427) (497298256331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (497298256331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497298256331249999999 rfl
  have hInt7 : (1 : Int) * 497298256331250000000 < (704655921128878671427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207357664797628671426 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P07AtanShifted.lo = N3.frac (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15940e755b3ee717
  have hBridge24 : q11EdgeS004G014082P07AtanShifted.hi = N3.frac (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3edc0d9c7a68b556
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (1498469976844953400150059659840837224941029356354854321079020544526766789633859047520014881256964986236769340755166371932205956650295659646083664449560869242082857 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P07AtanShifted.hi) = N3.frac (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (1498469976842735805925616588080242247644648182972687196332477696570541971749201889437722544425613793585670396329181194570663616476868753332225331845075035973282263 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P07AtanShifted.lo) = N3.frac (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P07AtanPositive.lo = N3.frac (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06fdd84c40023c21
  have hBridge46 : q11EdgeS004G014082P07AtanPositive.hi = N3.frac (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35575f7d5b9b2ebe
  have hInt47 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P07AtanShifted.hi) = q11EdgeS004G014082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P07AtanShifted.lo) = q11EdgeS004G014082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P07AtanValue_exact : atanI q11EdgeS004G014082P07AtanArgument = q11EdgeS004G014082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P07AtanArgument q11EdgeS004G014082P07AtanMagnitude q11EdgeS004G014082P07AtanPositive q11EdgeS004G014082P07AtanValue
    q11EdgeS004G014082P07AtanMagnitude_exact q11EdgeS004G014082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P07AtanArgument = N3.frac (704655921128878671427) (497298256331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (497298256331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497298256331249999999 rfl
  have hInt7 : (0 : Int) * 497298256331250000000 ≤ (704655921128878671427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704655921128878671427 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P07AtanPositive.lo = N3.frac (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06fdd84c40023c21
  have hBridge10 : q11EdgeS004G014082P07AtanPositive.hi = N3.frac (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35575f7d5b9b2ebe
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1051390083536 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 996260292446163243247731851563082552023125578346089513144307375273638295294841534839616252859174206667308874232024357428570587838528455226315091877608268746457088 rfl
  have hInt13 : (2331556570372589927044786689783538364351661687537410896670091390358485086270867952821074010077303065163707867761737596851395733132442115707631121567052740912802263 : Int) * 1099511627776 < ((1051390083536 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1442010336205262726354402978149406771028424217608244147509426402662514595953277860300584074450434180688398539048874713455534991615261356543028908122391731253542911 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P07AtanPositive.lo) = N3.frac (1051390083536) 1099511627776 := root129_rdn_cert (1051390083536 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1051390083538 : Int)-1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) < (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 996260312663329931517659640948432577068052971263883215916548214440112455151791866906386049125326068436503297721489564075759400473710538031803913341664653320650751 rfl
  have hInt17 : (2331556570374807521281421114687390471496053535068140468031891987294481572458793779793047111364894854790507813824270816149716610372273517375909982068807523240449577 : Int) * 1099511627776 ≤ (1051390083538 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1442010315988096038084475188764056745983496824690450444737185563496040436096327528233814278184282318919204115559409506808346178980079273737540086658335346679349248 rfl
  have hBridge18 : (rup q11EdgeS004G014082P07AtanPositive.hi) = N3.frac (1051390083538) 1099511627776 := root129_rup_cert (1051390083538 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P07AtanValue.lo = N3.frac (65711880221) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G014082P07AtanValue.hi = N3.frac (525695041769) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1051390083536 : Int) * 68719476736 = (65711880221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P07AtanPositive.lo) = q11EdgeS004G014082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1051390083538 : Int) * 549755813888 = (525695041769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P07AtanPositive.hi) = q11EdgeS004G014082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P07 : EV := ⟨⟨((-64756916437 : Rat) / 549755813888), ((-129513832857 : Rat) / 1099511627776)⟩, ⟨((228770414677 : Rat) / 1099511627776), ((57192603673 : Rat) / 274877906944)⟩, ⟨((65711880221 : Rat) / 68719476736), ((525695041769 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082P07AtU_exact : edge q11EdgeS004G014082P07U q11EdgeS004G014082Y = q11EdgeS004G014082P07 := by
  refine q11Edge082_exact q11EdgeS004G014082P07U q11EdgeS004G014082Y q11EdgeS004G014082P07LogArgument q11EdgeS004G014082P07AtanArgument q11EdgeS004G014082P07LogValue q11EdgeS004G014082P07AtanValue q11EdgeS004G014082P07
    q11EdgeS004G014082P07LogArgument_exact q11EdgeS004G014082P07AtanArgument_exact q11EdgeS004G014082P07LogValue_exact q11EdgeS004G014082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P07U = N3.frac (704655921128878671427) (700454108274091380625) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (700454108274091380625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700454108274091380624 rfl
  have hInt18 : (0 : Int) * 700454108274091380625 ≤ (704655921128878671427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704655921128878671427 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P07LogValue.lo = N3.frac (228770414677) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G014082P07LogValue.hi = N3.frac (57192603673) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (228770414677 : Int) * (1099511627776 : Int) = (228770414677 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) = N3.frac (228770414677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (57192603673 : Int) * (274877906944 : Int) = (57192603673 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) = N3.frac (57192603673) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P07AtanValue.lo = N3.frac (65711880221) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G014082P07AtanValue.hi = N3.frac (525695041769) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((228770414677 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-870741213099 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) - (1 : Rat)) = N3.frac (-870741213099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (770157436770832763878364938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (704655921128878671427 : Int) * (-870741213099 : Int) * (770157436770832763878364938240000 : Int) = (-613572951581153079879933409422273 : Int) * 700454108274091380625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) - (1 : Rat))) = N3.frac (-613572951581153079879933409422273) (770157436770832763878364938240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (46283499805939468983074816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (65711880221 : Int) * (46283499805939468983074816 : Int) = (31421541782837745095390625 : Int) * 1120726573238546209 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.lo) = N3.frac (31421541782837745095390625) (46283499805939468983074816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (770157436770832763878364938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (46283499805939468983074816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (770157436770832763878364938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-613572951581153079879933409422273 : Int) * 46283499805939468983074816 + (31421541782837745095390625 : Int) * 770157436770832763878364938240000) * (770157436770832763878364938240000 : Int) = (-90718496314733001492633409422273 : Int) * 770157436770832763878364938240000 * 46283499805939468983074816 := rfl
  have hBridge57 : ((q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.lo)) = N3.frac (-90718496314733001492633409422273) (770157436770832763878364938240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((57192603673 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-217685303271 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) - (1 : Rat)) = N3.frac (-217685303271) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (700454108274091380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (192539359192708190969591234560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (704655921128878671427 : Int) * (-217685303271 : Int) * (192539359192708190969591234560000 : Int) = (-153393237892645810265750057337717 : Int) * 700454108274091380625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) - (1 : Rat))) = N3.frac (-153393237892645810265750057337717) (192539359192708190969591234560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (525695041769 : Int) * (4813483979817704774239780864 : Int) = (3267840345421341718124765625 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.hi) = N3.frac (3267840345421341718124765625) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (192539359192708190969591234560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (192539359192708190969591234560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-153393237892645810265750057337717 : Int) * 4813483979817704774239780864 + (3267840345421341718124765625 : Int) * 192539359192708190969591234560000) * (192539359192708190969591234560000 : Int) = (-22679624075792141540759432337717 : Int) * 192539359192708190969591234560000 * 4813483979817704774239780864 := rfl
  have hBridge77 : ((q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.hi)) = N3.frac (-22679624075792141540759432337717) (192539359192708190969591234560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (770157436770832763878364938240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-129513832874 : Int) * 770157436770832763878364938240000 ≤ (-90718496314733001492633409422273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202717136754463008872649721905152 rfl
  have hInt80 : (-90718496314733001492633409422273 : Int) * 1099511627776 < ((-129513832874 : Int)+1) * 770157436770832763878364938240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567440300016369755005715216334847 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.lo))) = N3.frac (-129513832874) 1099511627776 := root129_rdn_cert (-129513832874 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (192539359192708190969591234560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-129513832857 : Int)-1) * 192539359192708190969591234560000 < (-22679624075792141540759432337717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148857315493792012516761542852607 rfl
  have hInt84 : (-22679624075792141540759432337717 : Int) * 1099511627776 ≤ (-129513832857 : Int) * 192539359192708190969591234560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43682043698916178452829691707392 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.hi))) = N3.frac (-129513832857) 1099511627776 := root129_rup_cert (-129513832857 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P07.g.lo = N3.frac (-64756916437) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-129513832874 : Int) * 549755813888 = (-64756916437 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.lo))) = q11EdgeS004G014082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P07.g.hi = N3.frac (-129513832857) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-129513832857 : Int) * 1099511627776 = (-129513832857 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P07AtanValue.hi))) = q11EdgeS004G014082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P07.l.lo = N3.frac (228770414677) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (228770414677 : Int) * 1099511627776 = (228770414677 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.lo) = q11EdgeS004G014082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P07.l.hi = N3.frac (57192603673) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (57192603673 : Int) * 274877906944 = (57192603673 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P07LogValue.hi) = q11EdgeS004G014082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P07.a.lo = N3.frac (65711880221) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65711880221 : Int) * 68719476736 = (65711880221 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G014082P07AtanValue.lo = q11EdgeS004G014082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P07.a.hi = N3.frac (525695041769) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (525695041769 : Int) * 549755813888 = (525695041769 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082P07AtanValue.hi = q11EdgeS004G014082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P07_exact : edge (q11EdgeS004G014082X - pinnedEdge 7) q11EdgeS004G014082Y = q11EdgeS004G014082P07 := by
  rw [q11EdgeS004G014082P07U_exact]
  exact q11EdgeS004G014082P07AtU_exact

end Li2Lean.P0.Q11Data
end
