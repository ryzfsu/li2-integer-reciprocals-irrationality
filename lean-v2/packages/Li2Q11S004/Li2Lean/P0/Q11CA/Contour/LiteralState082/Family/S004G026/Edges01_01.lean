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
def q11EdgeS004G026082P01U : Rat := ((4811871103226800963703 : Rat) / 3007671166742572422500)
def q11EdgeS004G026082P01LogArgument : Rat := ((29809799427855920717882098825954609523472209 : Rat) / 9046085847254626884191453072657518506250000)
def q11EdgeS004G026082P01AtanArgument : Rat := ((4811871103226800963703 : Rat) / 2579863545575000000000)
theorem q11EdgeS004G026082P01U_exact : q11EdgeS004G026082X - pinnedEdge 1 = q11EdgeS004G026082P01U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (12 : Int) * 6015342333485144845000) * (3007671166742572422500 : Int) = (4811871103226800963703 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 1) = N3.frac (4811871103226800963703) (3007671166742572422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P01U = N3.frac (4811871103226800963703) (3007671166742572422500) := rfl
  have hInt9 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4811871103226800963703 : Int) * 3007671166742572422500 = (4811871103226800963703 : Int) * 3007671166742572422500 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 1) = q11EdgeS004G026082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P01LogArgument_exact : q11EdgeS004G026082P01U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P01LogArgument := by
  have hBridge1 : q11EdgeS004G026082P01U = N3.frac (4811871103226800963703) (3007671166742572422500) := rfl
  have hInt2 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4811871103226800963703 : Int) * (4811871103226800963703 : Int) * (9046085847254626884191453072657518506250000 : Int) = (23154103514069110615801473825954609523472209 : Int) * 3007671166742572422500 * 3007671166742572422500 := rfl
  have hBridge6 : (q11EdgeS004G026082P01U * q11EdgeS004G026082P01U) = N3.frac (23154103514069110615801473825954609523472209) (9046085847254626884191453072657518506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01U ^ 2) = (q11EdgeS004G026082P01U * q11EdgeS004G026082P01U) := pow_two q11EdgeS004G026082P01U
  have hBridge8 : (q11EdgeS004G026082P01U ^ 2) = N3.frac (23154103514069110615801473825954609523472209) (9046085847254626884191453072657518506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23154103514069110615801473825954609523472209 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 9046085847254626884191453072657518506250000) * (9046085847254626884191453072657518506250000 : Int) = (29809799427855920717882098825954609523472209 : Int) * 9046085847254626884191453072657518506250000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P01U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (29809799427855920717882098825954609523472209) (9046085847254626884191453072657518506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P01LogArgument = N3.frac (29809799427855920717882098825954609523472209) (9046085847254626884191453072657518506250000) := rfl
  have hInt23 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29809799427855920717882098825954609523472209 : Int) * 9046085847254626884191453072657518506250000 = (29809799427855920717882098825954609523472209 : Int) * 9046085847254626884191453072657518506250000 := rfl
  have hBridge26 : ((q11EdgeS004G026082P01U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P01AtanArgument_exact : q11EdgeS004G026082P01U / q11EdgeS004G026082Y = q11EdgeS004G026082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P01U = N3.frac (4811871103226800963703) (3007671166742572422500) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4811871103226800963703 : Int) * 1203068466697028969 * (2579863545575000000000 : Int) = (4811871103226800963703 : Int) * 3007671166742572422500 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P01U / q11EdgeS004G026082Y) = N3.frac (4811871103226800963703) (2579863545575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P01AtanArgument = N3.frac (4811871103226800963703) (2579863545575000000000) := rfl
  have hInt10 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4811871103226800963703 : Int) * 2579863545575000000000 = (4811871103226800963703 : Int) * 2579863545575000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P01U / q11EdgeS004G026082Y) = q11EdgeS004G026082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P01LogK : Int := 2
def q11EdgeS004G026082P01LogDown : Rat := ((905812238741 : Rat) / 1099511627776)
def q11EdgeS004G026082P01LogUp : Rat := ((452906119371 : Rat) / 549755813888)
def q11EdgeS004G026082P01LogY : Rat := ((-193699389035 : Rat) / 2005323866517)
theorem q11EdgeS004G026082P01LogK_exact : logRed q11EdgeS004G026082P01LogArgument = q11EdgeS004G026082P01LogK := by
  have hBridge1 : q11EdgeS004G026082P01LogArgument = N3.frac (29809799427855920717882098825954609523472209) (9046085847254626884191453072657518506250000) := rfl
  have hInt2 : (9046085847254626884191453072657518506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4352173707028441685704152161741728799222689 : Int) * 29809799427855920717882098825954609523472209 + (-14341829988389917497908381277672371160553279 : Int) * 9046085847254626884191453072657518506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P01LogArgument.num = (29809799427855920717882098825954609523472209 : Int) ∧ q11EdgeS004G026082P01LogArgument.den = (9046085847254626884191453072657518506250000 : Nat) := N3.canonical hInt2 (4352173707028441685704152161741728799222689) (-14341829988389917497908381277672371160553279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 29809799427855920717882098825954609523472209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (29809799427855920717882098825954609523472209 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 29809799427855920717882098825954609523472209 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9046085847254626884191453072657518506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9046085847254626884191453072657518506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9046085847254626884191453072657518506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29809799427855920717882098825954609523472209 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (29809799427855920717882098825954609523472209 : Int) * 9046085847254626884191453072657518506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P01LogArgument / pow2z (2 : Int)) = N3.frac (29809799427855920717882098825954609523472209) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (29809799427855920717882098825954609523472209 : Int) * 3 ≤ (4 : Int) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55307975272506267993416952684656467529583373 rfl
  have hBridge42 : (q11EdgeS004G026082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt45 : (2 : Int) * 36184343389018507536765812290630074025000000 ≤ (29809799427855920717882098825954609523472209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17060711505530747080114671896603680520416627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29809799427855920717882098825954609523472209 : Int) - (Nat.log2 9046085847254626884191453072657518506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G026082P01LogDown_exact : rdn (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK) = q11EdgeS004G026082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogArgument = N3.frac (29809799427855920717882098825954609523472209) (9046085847254626884191453072657518506250000) := rfl
  have hInt10 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29809799427855920717882098825954609523472209 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (29809799427855920717882098825954609523472209 : Int) * 9046085847254626884191453072657518506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK) = N3.frac (29809799427855920717882098825954609523472209) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (36184343389018507536765812290630074025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (905812238741 : Int) * 36184343389018507536765812290630074025000000 ≤ (29809799427855920717882098825954609523472209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17979479557327153769650544195597394563477184 rfl
  have hInt18 : (29809799427855920717882098825954609523472209 : Int) * 1099511627776 < ((905812238741 : Int)+1) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18204863831691353767115268095032679461522815 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK)) = N3.frac (905812238741) 1099511627776 := root129_rdn_cert (905812238741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P01LogDown = N3.frac (905812238741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (905812238741 : Int) * 1099511627776 = (905812238741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK)) = q11EdgeS004G026082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P01LogUp_exact : rup (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK) = q11EdgeS004G026082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogArgument = N3.frac (29809799427855920717882098825954609523472209) (9046085847254626884191453072657518506250000) := rfl
  have hInt10 : (9046085847254626884191453072657518506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29809799427855920717882098825954609523472209 : Int) * 1 * (36184343389018507536765812290630074025000000 : Int) = (29809799427855920717882098825954609523472209 : Int) * 9046085847254626884191453072657518506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK) = N3.frac (29809799427855920717882098825954609523472209) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (36184343389018507536765812290630074025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((905812238742 : Int)-1) * 36184343389018507536765812290630074025000000 < (29809799427855920717882098825954609523472209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17979479557327153769650544195597394563477183 rfl
  have hInt18 : (29809799427855920717882098825954609523472209 : Int) * 1099511627776 ≤ (905812238742 : Int) * 36184343389018507536765812290630074025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18204863831691353767115268095032679461522816 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK)) = N3.frac (905812238742) 1099511627776 := root129_rup_cert (905812238742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P01LogUp = N3.frac (452906119371) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (905812238742 : Int) * 549755813888 = (452906119371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P01LogArgument / pow2z q11EdgeS004G026082P01LogK)) = q11EdgeS004G026082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P01LogY_exact : logCoordinate q11EdgeS004G026082P01LogDown = q11EdgeS004G026082P01LogY := by
  have hBridge1 : q11EdgeS004G026082P01LogDown = N3.frac (905812238741) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((905812238741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-193699389035 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P01LogDown - (1 : Rat)) = N3.frac (-193699389035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((905812238741 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2005323866517 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P01LogDown + (1 : Rat)) = N3.frac (2005323866517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-193699389035 : Int) * 1099511627776 * (2005323866517 : Int) = (-193699389035 : Int) * 1099511627776 * (2005323866517 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P01LogDown - (1 : Rat)) / (q11EdgeS004G026082P01LogDown + (1 : Rat))) = N3.frac (-193699389035) (2005323866517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P01LogDown = ((q11EdgeS004G026082P01LogDown - (1 : Rat)) / (q11EdgeS004G026082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P01LogDown = N3.frac (-193699389035) (2005323866517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt23 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-193699389035 : Int) * 2005323866517 = (-193699389035 : Int) * 2005323866517 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P01LogDown = q11EdgeS004G026082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P01LogH0 : Rat := ((3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124 : Rat) / 2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799)
def q11EdgeS004G026082P01LogH1 : Rat := ((249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477 : Rat) / 745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591)
def q11EdgeS004G026082P01LogH2 : Rat := ((186698066083030113168180056661019697903714529199214404219466707190050752544 : Rat) / 927265498934858539419145109981374661524659769115252602296109787179306139595)
def q11EdgeS004G026082P01LogH3 : Rat := ((6636377591581594992084799812669027000054690834053 : Rat) / 46117425148205668898342343949850740260691565377671)
def q11EdgeS004G026082P01LogH4 : Rat := ((550274530687189995986484 : Rat) / 4914951322872177685647131)
def q11EdgeS004G026082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P01LogP1 : Rat := ((37519453312532278231225 : Rat) / 4021323809622690833711289)
def q11EdgeS004G026082P01LogP2 : Rat := ((1407709376871289345835163976249836014565000625 : Rat) / 16171045181838351431886276449947662169333406041521)
def q11EdgeS004G026082P01LogP3 : Rat := ((52816486243136246301505353272256327597813793561467281870466019515625 : Rat) / 65029009016210858608615371349343158080950165626264468212973933126860430569)
def q11EdgeS004G026082P01LogP4 : Rat := ((1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625 : Rat) / 261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441)
def q11EdgeS004G026082P01LogP5 : Rat := ((74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625 : Rat) / 1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449)
def q11EdgeS004G026082P01LogP6 : Rat := ((2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625 : Rat) / 4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761)
theorem q11EdgeS004G026082P01LogH6_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 6 0 = q11EdgeS004G026082P01LogH6 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P01LogH5_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 5 1 = q11EdgeS004G026082P01LogH5 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37519453312532278231225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4021323809622690833711289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH6)) = q11EdgeS004G026082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 5 0 q11EdgeS004G026082P01LogH6 q11EdgeS004G026082P01LogH5 q11EdgeS004G026082P01LogH6_exact hBridge32
theorem q11EdgeS004G026082P01LogH4_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 4 2 = q11EdgeS004G026082P01LogH4 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH4 = N3.frac (550274530687189995986484) (4914951322872177685647131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44234561905849599170824179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37519453312532278231225 : Int) * (1 : Int) * (44234561905849599170824179 : Int) = (37519453312532278231225 : Int) * 4021323809622690833711289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH5) = N3.frac (37519453312532278231225) (44234561905849599170824179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44234561905849599170824179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4914951322872177685647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44234561905849599170824179 + (37519453312532278231225 : Int) * 9) * (4914951322872177685647131 : Int) = (550274530687189995986484 : Int) * 9 * 44234561905849599170824179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH5)) = N3.frac (550274530687189995986484) (4914951322872177685647131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4914951322872177685647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4914951322872177685647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (550274530687189995986484 : Int) * 4914951322872177685647131 = (550274530687189995986484 : Int) * 4914951322872177685647131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH5)) = q11EdgeS004G026082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 4 1 q11EdgeS004G026082P01LogH5 q11EdgeS004G026082P01LogH4 q11EdgeS004G026082P01LogH5_exact hBridge32
theorem q11EdgeS004G026082P01LogH3_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 3 3 = q11EdgeS004G026082P01LogH3 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH3 = N3.frac (6636377591581594992084799812669027000054690834053) (46117425148205668898342343949850740260691565377671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P01LogH4 = N3.frac (550274530687189995986484) (4914951322872177685647131) := rfl
  have hInt19 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4914951322872177685647131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6588203592600809842620334849978677180098795053953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37519453312532278231225 : Int) * (550274530687189995986484 : Int) * (6588203592600809842620334849978677180098795053953 : Int) = (6881999854397878494923566098621402850842254300 : Int) * 4021323809622690833711289 * 4914951322872177685647131 := rfl
  have hBridge23 : ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH4) = N3.frac (6881999854397878494923566098621402850842254300) (6588203592600809842620334849978677180098795053953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6588203592600809842620334849978677180098795053953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46117425148205668898342343949850740260691565377671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6588203592600809842620334849978677180098795053953 + (6881999854397878494923566098621402850842254300 : Int) * 7) * (46117425148205668898342343949850740260691565377671 : Int) = (6636377591581594992084799812669027000054690834053 : Int) * 7 * 6588203592600809842620334849978677180098795053953 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH4)) = N3.frac (6636377591581594992084799812669027000054690834053) (46117425148205668898342343949850740260691565377671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46117425148205668898342343949850740260691565377671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46117425148205668898342343949850740260691565377671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6636377591581594992084799812669027000054690834053 : Int) * 46117425148205668898342343949850740260691565377671 = (6636377591581594992084799812669027000054690834053 : Int) * 46117425148205668898342343949850740260691565377671 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH4)) = q11EdgeS004G026082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 3 2 q11EdgeS004G026082P01LogH4 q11EdgeS004G026082P01LogH3 q11EdgeS004G026082P01LogH4_exact hBridge32
theorem q11EdgeS004G026082P01LogH2_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 2 4 = q11EdgeS004G026082P01LogH2 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH2 = N3.frac (186698066083030113168180056661019697903714529199214404219466707190050752544) (927265498934858539419145109981374661524659769115252602296109787179306139595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P01LogH3 = N3.frac (6636377591581594992084799812669027000054690834053) (46117425148205668898342343949850740260691565377671) := rfl
  have hInt19 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46117425148205668898342343949850740260691565377671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185453099786971707883829021996274932304931953823050520459221957435861227919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37519453312532278231225 : Int) * (6636377591581594992084799812669027000054690834053 : Int) * (185453099786971707883829021996274932304931953823050520459221957435861227919 : Int) = (248993259211681056870206932948953119756515075232776752048949950837904925 : Int) * 4021323809622690833711289 * 46117425148205668898342343949850740260691565377671 := rfl
  have hBridge23 : ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH3) = N3.frac (248993259211681056870206932948953119756515075232776752048949950837904925) (185453099786971707883829021996274932304931953823050520459221957435861227919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185453099786971707883829021996274932304931953823050520459221957435861227919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (927265498934858539419145109981374661524659769115252602296109787179306139595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185453099786971707883829021996274932304931953823050520459221957435861227919 + (248993259211681056870206932948953119756515075232776752048949950837904925 : Int) * 5) * (927265498934858539419145109981374661524659769115252602296109787179306139595 : Int) = (186698066083030113168180056661019697903714529199214404219466707190050752544 : Int) * 5 * 185453099786971707883829021996274932304931953823050520459221957435861227919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH3)) = N3.frac (186698066083030113168180056661019697903714529199214404219466707190050752544) (927265498934858539419145109981374661524659769115252602296109787179306139595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (927265498934858539419145109981374661524659769115252602296109787179306139595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (927265498934858539419145109981374661524659769115252602296109787179306139595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186698066083030113168180056661019697903714529199214404219466707190050752544 : Int) * 927265498934858539419145109981374661524659769115252602296109787179306139595 = (186698066083030113168180056661019697903714529199214404219466707190050752544 : Int) * 927265498934858539419145109981374661524659769115252602296109787179306139595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH3)) = q11EdgeS004G026082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 2 3 q11EdgeS004G026082P01LogH3 q11EdgeS004G026082P01LogH2 q11EdgeS004G026082P01LogH3_exact hBridge32
theorem q11EdgeS004G026082P01LogH1_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 1 5 = q11EdgeS004G026082P01LogH1 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH1 = N3.frac (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477) (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P01LogH2 = N3.frac (186698066083030113168180056661019697903714529199214404219466707190050752544) (927265498934858539419145109981374661524659769115252602296109787179306139595) := rfl
  have hInt19 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (927265498934858539419145109981374661524659769115252602296109787179306139595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37519453312532278231225 : Int) * (186698066083030113168180056661019697903714529199214404219466707190050752544 : Int) * (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) = (1400961874788462872578282294505642725464521878774211719229933676138592767320193686042020097797280 : Int) * 4021323809622690833711289 * 927265498934858539419145109981374661524659769115252602296109787179306139595 := rfl
  have hBridge23 : ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH2) = N3.frac (1400961874788462872578282294505642725464521878774211719229933676138592767320193686042020097797280) (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 + (1400961874788462872578282294505642725464521878774211719229933676138592767320193686042020097797280 : Int) * 3) * (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) = (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477 : Int) * 3 * 745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH2)) = N3.frac (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477) (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477 : Int) * 745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 = (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477 : Int) * 745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH2)) = q11EdgeS004G026082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 1 4 q11EdgeS004G026082P01LogH2 q11EdgeS004G026082P01LogH1 q11EdgeS004G026082P01LogH2_exact hBridge32
theorem q11EdgeS004G026082P01LogH0_exact : hsum (q11EdgeS004G026082P01LogY ^ 2) 0 6 = q11EdgeS004G026082P01LogH0 := by
  have hBridge1 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt2 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge6 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge8 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P01LogH0 = N3.frac (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124) (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P01LogH1 = N3.frac (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477) (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591) := rfl
  have hInt19 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37519453312532278231225 : Int) * (249989950455349163620353928115437167609832100463509784916278759923169789802385767832335774588556477 : Int) * (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) = (9379486274711730293764516734994574062872379818692534226175426252685342678580407755009962477369609936734988967703577394325 : Int) * 4021323809622690833711289 * 745766965741682102243326937462794574653102735754206719591146478741093591105196722438881263472277591 := rfl
  have hBridge23 : ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH1) = N3.frac (9379486274711730293764516734994574062872379818692534226175426252685342678580407755009962477369609936734988967703577394325) (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 + (9379486274711730293764516734994574062872379818692534226175426252685342678580407755009962477369609936734988967703577394325 : Int) * 1) * (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) = (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124 : Int) * 1 * 2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH1)) = N3.frac (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124) (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124 : Int) * 2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 = (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124 : Int) * 2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P01LogY ^ 2) * q11EdgeS004G026082P01LogH1)) = q11EdgeS004G026082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 0 5 q11EdgeS004G026082P01LogH1 q11EdgeS004G026082P01LogH0 q11EdgeS004G026082P01LogH1_exact hBridge32
theorem q11EdgeS004G026082P01LogP0_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P01LogP0 := by
  have hBridge1 : q11EdgeS004G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P01LogP1_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P01LogP1 := by
  have hBridge1 : q11EdgeS004G026082P01LogP1 = N3.frac (37519453312532278231225) (4021323809622690833711289) := rfl
  have hBridge2 : q11EdgeS004G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt4 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge8 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge10 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37519453312532278231225 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 1 * 4021323809622690833711289 := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogP0 * (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37519453312532278231225 : Int) * 4021323809622690833711289 = (37519453312532278231225 : Int) * 4021323809622690833711289 := rfl
  have hBridge19 : (q11EdgeS004G026082P01LogP0 * (q11EdgeS004G026082P01LogY ^ 2)) = q11EdgeS004G026082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 0 q11EdgeS004G026082P01LogP0 q11EdgeS004G026082P01LogP1 q11EdgeS004G026082P01LogP0_exact hBridge19
theorem q11EdgeS004G026082P01LogP2_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P01LogP2 := by
  have hBridge1 : q11EdgeS004G026082P01LogP2 = N3.frac (1407709376871289345835163976249836014565000625) (16171045181838351431886276449947662169333406041521) := rfl
  have hBridge2 : q11EdgeS004G026082P01LogP1 = N3.frac (37519453312532278231225) (4021323809622690833711289) := rfl
  have hBridge3 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt4 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge8 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge10 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge9.trans hBridge8
  have hInt11 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16171045181838351431886276449947662169333406041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37519453312532278231225 : Int) * (37519453312532278231225 : Int) * (16171045181838351431886276449947662169333406041521 : Int) = (1407709376871289345835163976249836014565000625 : Int) * 4021323809622690833711289 * 4021323809622690833711289 := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogP1 * (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (1407709376871289345835163976249836014565000625) (16171045181838351431886276449947662169333406041521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16171045181838351431886276449947662169333406041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16171045181838351431886276449947662169333406041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1407709376871289345835163976249836014565000625 : Int) * 16171045181838351431886276449947662169333406041521 = (1407709376871289345835163976249836014565000625 : Int) * 16171045181838351431886276449947662169333406041521 := rfl
  have hBridge19 : (q11EdgeS004G026082P01LogP1 * (q11EdgeS004G026082P01LogY ^ 2)) = q11EdgeS004G026082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 1 q11EdgeS004G026082P01LogP1 q11EdgeS004G026082P01LogP2 q11EdgeS004G026082P01LogP1_exact hBridge19
theorem q11EdgeS004G026082P01LogP3_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P01LogP3 := by
  have hBridge1 : q11EdgeS004G026082P01LogP3 = N3.frac (52816486243136246301505353272256327597813793561467281870466019515625) (65029009016210858608615371349343158080950165626264468212973933126860430569) := rfl
  have hBridge2 : q11EdgeS004G026082P01LogP2 = N3.frac (1407709376871289345835163976249836014565000625) (16171045181838351431886276449947662169333406041521) := rfl
  have hBridge3 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt4 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge8 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge10 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge9.trans hBridge8
  have hInt11 : (16171045181838351431886276449947662169333406041521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65029009016210858608615371349343158080950165626264468212973933126860430569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1407709376871289345835163976249836014565000625 : Int) * (37519453312532278231225 : Int) * (65029009016210858608615371349343158080950165626264468212973933126860430569 : Int) = (52816486243136246301505353272256327597813793561467281870466019515625 : Int) * 16171045181838351431886276449947662169333406041521 * 4021323809622690833711289 := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogP2 * (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (52816486243136246301505353272256327597813793561467281870466019515625) (65029009016210858608615371349343158080950165626264468212973933126860430569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65029009016210858608615371349343158080950165626264468212973933126860430569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65029009016210858608615371349343158080950165626264468212973933126860430569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52816486243136246301505353272256327597813793561467281870466019515625 : Int) * 65029009016210858608615371349343158080950165626264468212973933126860430569 = (52816486243136246301505353272256327597813793561467281870466019515625 : Int) * 65029009016210858608615371349343158080950165626264468212973933126860430569 := rfl
  have hBridge19 : (q11EdgeS004G026082P01LogP2 * (q11EdgeS004G026082P01LogY ^ 2)) = q11EdgeS004G026082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 2 q11EdgeS004G026082P01LogP2 q11EdgeS004G026082P01LogP3 q11EdgeS004G026082P01LogP2_exact hBridge19
theorem q11EdgeS004G026082P01LogP4_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P01LogP4 := by
  have hBridge1 : q11EdgeS004G026082P01LogP4 = N3.frac (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625) (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441) := rfl
  have hBridge2 : q11EdgeS004G026082P01LogP3 = N3.frac (52816486243136246301505353272256327597813793561467281870466019515625) (65029009016210858608615371349343158080950165626264468212973933126860430569) := rfl
  have hBridge3 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt4 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge8 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge10 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge9.trans hBridge8
  have hInt11 : (65029009016210858608615371349343158080950165626264468212973933126860430569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52816486243136246301505353272256327597813793561467281870466019515625 : Int) * (37519453312532278231225 : Int) * (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 : Int) = (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625 : Int) * 65029009016210858608615371349343158080950165626264468212973933126860430569 * 4021323809622690833711289 := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogP3 * (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625) (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625 : Int) * 261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 = (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625 : Int) * 261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 := rfl
  have hBridge19 : (q11EdgeS004G026082P01LogP3 * (q11EdgeS004G026082P01LogY ^ 2)) = q11EdgeS004G026082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 3 q11EdgeS004G026082P01LogP3 q11EdgeS004G026082P01LogP4 q11EdgeS004G026082P01LogP3_exact hBridge19
theorem q11EdgeS004G026082P01LogP5_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P01LogP5 := by
  have hBridge1 : q11EdgeS004G026082P01LogP5 = N3.frac (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625) (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449) := rfl
  have hBridge2 : q11EdgeS004G026082P01LogP4 = N3.frac (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625) (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441) := rfl
  have hBridge3 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt4 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge8 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge10 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge9.trans hBridge8
  have hInt11 : (261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1981645689731353739441278883894538925697377104717656363568298949008693204434243206250390625 : Int) * (37519453312532278231225 : Int) * (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 : Int) = (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625 : Int) * 261502702273057360526880874175265630073165894355371187389103310727396454023900149426620702775993441 * 4021323809622690833711289 := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogP4 * (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625) (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625 : Int) * 1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 = (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625 : Int) * 1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 := rfl
  have hBridge19 : (q11EdgeS004G026082P01LogP4 * (q11EdgeS004G026082P01LogY ^ 2)) = q11EdgeS004G026082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 4 q11EdgeS004G026082P01LogP4 q11EdgeS004G026082P01LogP5 q11EdgeS004G026082P01LogP4_exact hBridge19
theorem q11EdgeS004G026082P01LogP6_exact : (q11EdgeS004G026082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P01LogP6 := by
  have hBridge1 : q11EdgeS004G026082P01LogP6 = N3.frac (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625) (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761) := rfl
  have hBridge2 : q11EdgeS004G026082P01LogP5 = N3.frac (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625) (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449) := rfl
  have hBridge3 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hInt4 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge8 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge10 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge9.trans hBridge8
  have hInt11 : (1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74350262937856351312168526163707215398540704640118954459881415872817833059962633036969653937094430786340322265625 : Int) * (37519453312532278231225 : Int) * (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 : Int) = (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625 : Int) * 1051587042931319318805607920708094384456377336275812899332849869118461921335191764589295212826907649093277150235659951655449 * 4021323809622690833711289 := rfl
  have hBridge15 : (q11EdgeS004G026082P01LogP5 * (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625) (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625 : Int) * 4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 = (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625 : Int) * 4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 := rfl
  have hBridge19 : (q11EdgeS004G026082P01LogP5 * (q11EdgeS004G026082P01LogY ^ 2)) = q11EdgeS004G026082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01LogY ^ 2) 5 q11EdgeS004G026082P01LogP5 q11EdgeS004G026082P01LogP6 q11EdgeS004G026082P01LogP5_exact hBridge19
def q11EdgeS004G026082P01LogPositive : QI := ⟨((163896641715 : Rat) / 137438953472), ((1311173133723 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082P01LogPositive_exact : logPos q11EdgeS004G026082P01LogArgument q11EdgeS004G026082P01LogK = q11EdgeS004G026082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P01LogArgument q11EdgeS004G026082P01LogK q11EdgeS004G026082P01LogDown q11EdgeS004G026082P01LogUp q11EdgeS004G026082P01LogY q11EdgeS004G026082P01LogH0 q11EdgeS004G026082P01LogP6 q11EdgeS004G026082P01LogPositive
    q11EdgeS004G026082P01LogDown_exact q11EdgeS004G026082P01LogUp_exact q11EdgeS004G026082P01LogY_exact q11EdgeS004G026082P01LogH0_exact q11EdgeS004G026082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P01LogDown = N3.frac (905812238741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P01LogUp = N3.frac (452906119371) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P01LogY = N3.frac (-193699389035) (2005323866517) := rfl
  have hBridge7 : q11EdgeS004G026082P01LogH0 = N3.frac (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124) (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799) := rfl
  have hBridge8 : q11EdgeS004G026082P01LogP6 = N3.frac (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625) (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (905812238741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 905812238740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2005323866517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2005323866516 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-193699389035 : Int) * 1 < (0 : Int) * 2005323866517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193699389034 rfl
  have hBridge16 : q11EdgeS004G026082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082P01LogY) = N3.frac (193699389035) (2005323866517) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-193699389035) (2005323866517))
  have hInt18 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-193699389035 : Int) * (3008349942041807565406053772087708188994022561049714506397636164109039710930793958620777791650402535128673528528659735819124 : Int) * (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) = (-582715545776975785846193417343746212641508481342335688150398723756141987127847800952313729499179495366239187585979033315568824068905340 : Int) * 2005323866517 * 2998970455767095835112289255352713614931150181231021972171460737856354368252213550865767829173032925191938539560956158424799 := rfl
  have hBridge22 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0) = N3.frac (-582715545776975785846193417343746212641508481342335688150398723756141987127847800952313729499179495366239187585979033315568824068905340) (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-582715545776975785846193417343746212641508481342335688150398723756141987127847800952313729499179495366239187585979033315568824068905340 : Int) * (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) = (-1165431091553951571692386834687492425283016962684671376300797447512283974255695601904627458998358990732478375171958066631137648137810680 : Int) * 1 * 6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) = N3.frac (-1165431091553951571692386834687492425283016962684671376300797447512283974255695601904627458998358990732478375171958066631137648137810680) (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8480057444992260012566547209439091671604503739055391934849162118983142523553019046714948338348849621113340825283569262603066833894271600440311931279148636190437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193699389035 : Int) * (2789581219071400356867252805644636607908608652077630203695782627150146422638310222432965940531123438254948149622902662626443359619140625 : Int) * (8480057444992260012566547209439091671604503739055391934849162118983142523553019046714948338348849621113340825283569262603066833894271600440311931279148636190437 : Int) = (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * 2005323866517 * 4228772013630433140977544858858075835404672998666229405230008625688608876343971192554048639542001279144067277542732082615863280800284598152069663761 := rfl
  have hBridge32 : ((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) = N3.frac (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875) (8480057444992260012566547209439091671604503739055391934849162118983142523553019046714948338348849621113340825283569262603066833894271600440311931279148636190437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2005323866517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-193699389035 : Int) * (-193699389035 : Int) * (4021323809622690833711289 : Int) = (37519453312532278231225 : Int) * 2005323866517 * 2005323866517 := rfl
  have hBridge37 : (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) = N3.frac (37519453312532278231225) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082P01LogY ^ 2) = (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogY) := pow_two q11EdgeS004G026082P01LogY
  have hBridge39 : (q11EdgeS004G026082P01LogY ^ 2) = N3.frac (37519453312532278231225) (4021323809622690833711289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4021323809622690833711289 - (37519453312532278231225 : Int) * 1) * (4021323809622690833711289 : Int) = (3983804356310158555480064 : Int) * 1 * 4021323809622690833711289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2)) = N3.frac (3983804356310158555480064) (4021323809622690833711289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8480057444992260012566547209439091671604503739055391934849162118983142523553019046714948338348849621113340825283569262603066833894271600440311931279148636190437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4021323809622690833711289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8400937450070778780981530158539460310377574781573599078653059026291255287808085398495002853708002863546929668875043076834395980330786696021093113370113067712512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3983804356310158555480064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * 4021323809622690833711289 * (8400937450070778780981530158539460310377574781573599078653059026291255287808085398495002853708002863546929668875043076834395980330786696021093113370113067712512 : Int) = (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * 8480057444992260012566547209439091671604503739055391934849162118983142523553019046714948338348849621113340825283569262603066833894271600440311931279148636190437 * (3983804356310158555480064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))) = N3.frac (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875) (8400937450070778780981530158539460310377574781573599078653059026291255287808085398495002853708002863546929668875043076834395980330786696021093113370113067712512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8400937450070778780981530158539460310377574781573599078653059026291255287808085398495002853708002863546929668875043076834395980330786696021093113370113067712512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * (4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 : Int) = (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * 1 * 8400937450070778780981530158539460310377574781573599078653059026291255287808085398495002853708002863546929668875043076834395980330786696021093113370113067712512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2)))) = N3.frac (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875) (4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G026082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G026082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((452906119371 : Int) * 1099511627776 - (905812238741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G026082P01LogUp - q11EdgeS004G026082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (905812238741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (905812238741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (905812238741 : Int) = (1 : Int) * 1099511627776 * (905812238741 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082P01LogUp - q11EdgeS004G026082P01LogDown) / q11EdgeS004G026082P01LogDown) = N3.frac (1) (905812238741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1165431091553951571692386834687492425283016962684671376300797447512283974255695601904627458998358990732478375171958066631137648137810680 : Int) * 4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 - (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * 6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083) * (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) = (-62678467703452735500243333131744419696070617086209586241908651074950483687456007517314246766051483078773028098351487716995196631085599561931114706748241274436895 : Int) * 6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 * 4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) = N3.frac (-62678467703452735500243333131744419696070617086209586241908651074950483687456007517314246766051483078773028098351487716995196631085599561931114706748241274436895) (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62678467703452735500243333131744419696070617086209586241908651074950483687456007517314246766051483078773028098351487716995196631085599561931114706748241274436895 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712) * (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 : Int) = (183915692605961582750286728576708089285966560551866345331170888164093621043243072289290686885905040820584028915450942763862079942537597257381585366590558968994566199287059558229 : Int) * 323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogK : Rat) * L2.lo)) = N3.frac (183915692605961582750286728576708089285966560551866345331170888164093621043243072289290686885905040820584028915450942763862079942537597257381585366590558968994566199287059558229) (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1165431091553951571692386834687492425283016962684671376300797447512283974255695601904627458998358990732478375171958066631137648137810680 : Int) * 4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 + (540340177797640739167067835052255710276492345024351853846535693885150565275831582870060453923842753392152003147560011394016807193260329354248046875 : Int) * 6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083) * (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) = (-62678467703369523112862496457912691249472569706827006420774900889458117190597694330261768702289493768868756314329096308510472389330920973623352616027687075218145 : Int) * 6013907029929122341291462980407218404901922344172198264062256421317962295881251749266123596053295936173645006511002771221940734858555083 * 4200468725035389390490765079269730155188787390786799539326529513145627643904042699247501426854001431773464834437521538417197990165393348010546556685056533856256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) = N3.frac (-62678467703369523112862496457912691249472569706827006420774900889458117190597694330261768702289493768868756314329096308510472389330920973623352616027687075218145) (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (905812238741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62678467703369523112862496457912691249472569706827006420774900889458117190597694330261768702289493768868756314329096308510472389330920973623352616027687075218145 : Int) * 905812238741 + (1 : Int) * 323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712) * (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) = (-62678467703012455634642867919722148316772010511226447240484195640747699366437325985936332082722747448569207560711361276517067703457145692382045513708537880806113 : Int) * 323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 * 905812238741 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogUp - q11EdgeS004G026082P01LogDown) / q11EdgeS004G026082P01LogDown)) = N3.frac (-62678467703012455634642867919722148316772010511226447240484195640747699366437325985936332082722747448569207560711361276517067703457145692382045513708537880806113) (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62678467703012455634642867919722148316772010511226447240484195640747699366437325985936332082722747448569207560711361276517067703457145692382045513708537880806113 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712) * (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 : Int) = (183915692606171524550522160913361665824736370464162009853973016332382782463147288615242425882644408403805433829055508699460092157261104273785411929245614000401162463997246853291 : Int) * 323436091827724983067788911103769221949536629090583564528142772512213328580611287842057609867758110246556792251689158458124245242735287796812084864749353106931712 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogUp - q11EdgeS004G026082P01LogDown) / q11EdgeS004G026082P01LogDown)) + ((q11EdgeS004G026082P01LogK : Rat) * L2.hi)) = N3.frac (183915692606171524550522160913361665824736370464162009853973016332382782463147288615242425882644408403805433829055508699460092157261104273785411929245614000401162463997246853291) (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1311173133720 : Int) * 154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 ≤ (183915692605961582750286728576708089285966560551866345331170888164093621043243072289290686885905040820584028915450942763862079942537597257381585366590558968994566199287059558229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116028818026556705842529883023134488848438597938065719939684760570704170030554864745491489660175564203283158610864004615736788024672694837466734653474075557104465561027245768704 rfl
  have hInt115 : (183915692605961582750286728576708089285966560551866345331170888164093621043243072289290686885905040820584028915450942763862079942537597257381585366590558968994566199287059558229 : Int) * 1099511627776 < ((1311173133720 : Int)+1) * 154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38197528860900656841619339877146092601802790902887899315449236637039154526087328019771881744356920922524027635859722828971199399574707256807826687215275098895534438972754231295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogK : Rat) * L2.lo))) = N3.frac (1311173133720) 1099511627776 := root129_rdn_cert (1311173133720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1311173133723 : Int)-1) * 154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 < (183915692606171524550522160913361665824736370464162009853973016332382782463147288615242425882644408403805433829055508699460092157261104273785411929245614000401162463997246853291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38409574766726008979312605977570995182261716709940692502013904012121859470101215937763954699684656314629725552707343926894846553706368308964021948820836160243883244481272610815 rfl
  have hInt119 : (183915692606171524550522160913361665824736370464162009853973016332382782463147288615242425882644408403805433829055508699460092157261104273785411929245614000401162463997246853291 : Int) * 1099511627776 ≤ (1311173133723 : Int) * 154226346887457362684149222900280581450241388840953619255133997207743324556642192765263371404532485125807186246723727444707987424247402094274561340689350656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115816772120731353704836616922709586267979672131012926753120093195621465086540976827499416704847828811177460694016383517813140870541033785310539391868514495756116755518727389184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogUp - q11EdgeS004G026082P01LogDown) / q11EdgeS004G026082P01LogDown)) + ((q11EdgeS004G026082P01LogK : Rat) * L2.hi))) = N3.frac (1311173133723) 1099511627776 := root129_rup_cert (1311173133723 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082P01LogPositive.lo = N3.frac (163896641715) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G026082P01LogPositive.hi = N3.frac (1311173133723) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1311173133720 : Int) * 137438953472 = (163896641715 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogK : Rat) * L2.lo))) = q11EdgeS004G026082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1311173133723 : Int) * 1099511627776 = (1311173133723 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082P01LogY * q11EdgeS004G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P01LogY) * q11EdgeS004G026082P01LogP6) / ((1 : Rat) - (q11EdgeS004G026082P01LogY ^ 2))))) + ((q11EdgeS004G026082P01LogUp - q11EdgeS004G026082P01LogDown) / q11EdgeS004G026082P01LogDown)) + ((q11EdgeS004G026082P01LogK : Rat) * L2.hi))) = q11EdgeS004G026082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082P01LogValue : QI := ⟨((163896641715 : Rat) / 137438953472), ((1311173133723 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082P01LogValue_exact : logI q11EdgeS004G026082P01LogArgument = q11EdgeS004G026082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P01LogArgument q11EdgeS004G026082P01LogK q11EdgeS004G026082P01LogPositive q11EdgeS004G026082P01LogValue q11EdgeS004G026082P01LogK_exact q11EdgeS004G026082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P01LogArgument = N3.frac (29809799427855920717882098825954609523472209) (9046085847254626884191453072657518506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9046085847254626884191453072657518506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9046085847254626884191453072657518506249999 rfl
  have hInt7 : (0 : Int) * 9046085847254626884191453072657518506250000 < (29809799427855920717882098825954609523472209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29809799427855920717882098825954609523472208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P01LogPositive.lo = N3.frac (163896641715) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G026082P01LogPositive.hi = N3.frac (1311173133723) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082P01LogValue.lo = N3.frac (163896641715) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G026082P01LogValue.hi = N3.frac (1311173133723) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (163896641715 : Int) * 137438953472 = (163896641715 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G026082P01LogPositive.lo = q11EdgeS004G026082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1311173133723 : Int) * 1099511627776 = (1311173133723 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082P01LogPositive.hi = q11EdgeS004G026082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P01AtanMagnitude : Rat := ((4811871103226800963703 : Rat) / 2579863545575000000000)
def q11EdgeS004G026082P01AtanReduced : Rat := ((2579863545575000000000 : Rat) / 4811871103226800963703)
def q11EdgeS004G026082P01AtanRatio : Rat := ((347855987923199036297 : Rat) / 12203605752028601927406)
def q11EdgeS004G026082P01AtanDown : Rat := ((3917609591 : Rat) / 137438953472)
def q11EdgeS004G026082P01AtanUp : Rat := ((31340876729 : Rat) / 1099511627776)
def q11EdgeS004G026082P01AtanIndex : Nat := 2
theorem q11EdgeS004G026082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P01AtanArgument = q11EdgeS004G026082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P01AtanArgument = N3.frac (4811871103226800963703) (2579863545575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt5 : (0 : Int) * 2579863545575000000000 ≤ (4811871103226800963703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4811871103226800963703 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P01AtanMagnitude = N3.frac (4811871103226800963703) (2579863545575000000000) := rfl
  have hInt8 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4811871103226800963703 : Int) * 2579863545575000000000 = (4811871103226800963703 : Int) * 2579863545575000000000 := rfl
  have hBridge11 : q11EdgeS004G026082P01AtanArgument = q11EdgeS004G026082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P01AtanMagnitude = q11EdgeS004G026082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P01AtanMagnitude = N3.frac (4811871103226800963703) (2579863545575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt5 : (1 : Int) * 2579863545575000000000 < (4811871103226800963703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232007557651800963702 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2579863545575000000000 * (4811871103226800963703 : Int) = (2579863545575000000000 : Int) * 1 * (4811871103226800963703 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082P01AtanMagnitude) = N3.frac (2579863545575000000000) (4811871103226800963703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082P01AtanReduced = N3.frac (2579863545575000000000) (4811871103226800963703) := rfl
  have hInt14 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2579863545575000000000 : Int) * 4811871103226800963703 = (2579863545575000000000 : Int) * 4811871103226800963703 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082P01AtanMagnitude) = q11EdgeS004G026082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082P01AtanIndex_exact : atIdx q11EdgeS004G026082P01AtanReduced = q11EdgeS004G026082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P01AtanReduced = N3.frac (2579863545575000000000) (4811871103226800963703) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4811871103226800963703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4811871103226800963702 rfl
  have hInt12 : (1 : Int) * 4811871103226800963703 ≤ (2579863545575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15827037261373199036297 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4811871103226800963703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4811871103226800963702 rfl
  have hInt24 : (3 : Int) * 4811871103226800963703 ≤ (2579863545575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6203295054919597108891 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4811871103226800963703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4811871103226800963702 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2579863545575000000000 : Int) * 8 < (5 : Int) * 4811871103226800963703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420447151534004818514 rfl
  have hBridge37 : q11EdgeS004G026082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G026082P01AtanIndex]
theorem q11EdgeS004G026082P01AtanRatio_exact : (q11EdgeS004G026082P01AtanReduced - (q11EdgeS004G026082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P01AtanReduced * ((q11EdgeS004G026082P01AtanIndex : Rat) / 4)) = q11EdgeS004G026082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P01AtanReduced = N3.frac (2579863545575000000000) (4811871103226800963703) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G026082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G026082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9623742206453601927406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2579863545575000000000 : Int) * 2 - (1 : Int) * 4811871103226800963703) * (9623742206453601927406 : Int) = (347855987923199036297 : Int) * 4811871103226800963703 * 2 := rfl
  have hBridge16 : (q11EdgeS004G026082P01AtanReduced - ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (347855987923199036297) (9623742206453601927406) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2579863545575000000000 : Int) * (1 : Int) * (4811871103226800963703 : Int) = (1289931772787500000000 : Int) * 4811871103226800963703 * 2 := rfl
  have hBridge22 : (q11EdgeS004G026082P01AtanReduced * ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (4811871103226800963703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4811871103226800963703 + (1289931772787500000000 : Int) * 1) * (4811871103226800963703 : Int) = (6101802876014300963703 : Int) * 1 * 4811871103226800963703 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P01AtanReduced * ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6101802876014300963703) (4811871103226800963703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9623742206453601927406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4811871103226800963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12203605752028601927406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6101802876014300963703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (347855987923199036297 : Int) * 4811871103226800963703 * (12203605752028601927406 : Int) = (347855987923199036297 : Int) * 9623742206453601927406 * (6101802876014300963703 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P01AtanReduced - ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P01AtanReduced * ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (347855987923199036297) (12203605752028601927406) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P01AtanRatio = N3.frac (347855987923199036297) (12203605752028601927406) := rfl
  have hInt35 : (12203605752028601927406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12203605752028601927406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (347855987923199036297 : Int) * 12203605752028601927406 = (347855987923199036297 : Int) * 12203605752028601927406 := rfl
  have hBridge38 : ((q11EdgeS004G026082P01AtanReduced - ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P01AtanReduced * ((q11EdgeS004G026082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P01AtanDown_exact : rdn q11EdgeS004G026082P01AtanRatio = q11EdgeS004G026082P01AtanDown := by
  have hBridge1 : q11EdgeS004G026082P01AtanRatio = N3.frac (347855987923199036297) (12203605752028601927406) := rfl
  have hInt2 : 0 < (12203605752028601927406 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31340876728 : Int) * 12203605752028601927406 ≤ (347855987923199036297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1625021135134326577904 rfl
  have hInt4 : (347855987923199036297 : Int) * 1099511627776 < ((31340876728 : Int)+1) * 12203605752028601927406 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10578584616894275349501 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P01AtanRatio) = N3.frac (31340876728) 1099511627776 := root129_rdn_cert (31340876728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31340876728 : Int) * 137438953472 = (3917609591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P01AtanRatio) = q11EdgeS004G026082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P01AtanUp_exact : rup q11EdgeS004G026082P01AtanRatio = q11EdgeS004G026082P01AtanUp := by
  have hBridge1 : q11EdgeS004G026082P01AtanRatio = N3.frac (347855987923199036297) (12203605752028601927406) := rfl
  have hInt2 : 0 < (12203605752028601927406 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31340876729 : Int)-1) * 12203605752028601927406 < (347855987923199036297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625021135134326577903 rfl
  have hInt4 : (347855987923199036297 : Int) * 1099511627776 ≤ (31340876729 : Int) * 12203605752028601927406 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10578584616894275349502 rfl
  have hBridge5 : (rup q11EdgeS004G026082P01AtanRatio) = N3.frac (31340876729) 1099511627776 := root129_rup_cert (31340876729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P01AtanUp = N3.frac (31340876729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31340876729 : Int) * 1099511627776 = (31340876729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P01AtanRatio) = q11EdgeS004G026082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P01AtanH0 : Rat := ((1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611 : Rat) / (495 * 2 ^ 370))
def q11EdgeS004G026082P01AtanH1 : Rat := ((20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549 : Rat) / (495 * 2 ^ 296))
def q11EdgeS004G026082P01AtanH2 : Rat := ((666871676886928924156563481232933657821364899420666749878002982715811 : Rat) / (495 * 2 ^ 222))
def q11EdgeS004G026082P01AtanH3 : Rat := ((35302072226282411422719019302637314142966098079 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G026082P01AtanH4 : Rat := ((207645996262096932717095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G026082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P01AtanP1 : Rat := ((15347664907495187281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G026082P01AtanP2 : Rat := ((235550818112759255559238106177264172961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G026082P01AtanP3 : Rat := ((3615155025080976964644546149001900520851426729454271309041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G026082P01AtanP4 : Rat := ((55484187913590193780813816447924427639179735759280004838154690747547323507521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G026082P01AtanP5 : Rat := ((851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G026082P01AtanP6 : Rat := ((13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G026082P01AtanH6_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 6 0 = q11EdgeS004G026082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P01AtanH5_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 5 1 = q11EdgeS004G026082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15347664907495187281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH6)) = q11EdgeS004G026082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P01AtanDown ^ 2) 5 0 q11EdgeS004G026082P01AtanH6 q11EdgeS004G026082P01AtanH5 q11EdgeS004G026082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_146af5492dd83f16 : q11EdgeS004G026082P01AtanH4 = N3.frac (207645996262096932717095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanH4_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 4 2 = q11EdgeS004G026082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH4 = N3.frac (207645996262096932717095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_146af5492dd83f16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15347664907495187281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-15347664907495187281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH5) = N3.frac (-15347664907495187281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-15347664907495187281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207645996262096932717095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH5)) = N3.frac (207645996262096932717095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207645996262096932717095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207645996262096932717095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH5)) = q11EdgeS004G026082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P01AtanDown ^ 2) 4 1 q11EdgeS004G026082P01AtanH5 q11EdgeS004G026082P01AtanH4 q11EdgeS004G026082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8137a7dcb327ff3d : q11EdgeS004G026082P01AtanH3 = N3.frac (35302072226282411422719019302637314142966098079) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanH3_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 3 3 = q11EdgeS004G026082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH3 = N3.frac (35302072226282411422719019302637314142966098079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8137a7dcb327ff3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P01AtanH4 = N3.frac (207645996262096932717095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_146af5492dd83f16
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15347664907495187281 : Int) * (207645996262096932717095 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3186881170013661924794063033955783215268695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH4) = N3.frac (-3186881170013661924794063033955783215268695) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3186881170013661924794063033955783215268695 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35302072226282411422719019302637314142966098079 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH4)) = N3.frac (35302072226282411422719019302637314142966098079) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35302072226282411422719019302637314142966098079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35302072226282411422719019302637314142966098079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH4)) = q11EdgeS004G026082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P01AtanDown ^ 2) 3 2 q11EdgeS004G026082P01AtanH4 q11EdgeS004G026082P01AtanH3 q11EdgeS004G026082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_942ab8450a1a4c71 : q11EdgeS004G026082P01AtanH2 = N3.frac (666871676886928924156563481232933657821364899420666749878002982715811) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanH2_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 2 4 = q11EdgeS004G026082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH2 = N3.frac (666871676886928924156563481232933657821364899420666749878002982715811) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_942ab8450a1a4c71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P01AtanH3 = N3.frac (35302072226282411422719019302637314142966098079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8137a7dcb327ff3d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15347664907495187281 : Int) * (35302072226282411422719019302637314142966098079 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-77400625009882152289028434160440270230885007442483805862274190457 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH3) = N3.frac (-77400625009882152289028434160440270230885007442483805862274190457) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-77400625009882152289028434160440270230885007442483805862274190457 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (666871676886928924156563481232933657821364899420666749878002982715811 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH3)) = N3.frac (666871676886928924156563481232933657821364899420666749878002982715811) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (666871676886928924156563481232933657821364899420666749878002982715811 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (666871676886928924156563481232933657821364899420666749878002982715811 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH3)) = q11EdgeS004G026082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P01AtanDown ^ 2) 2 3 q11EdgeS004G026082P01AtanH3 q11EdgeS004G026082P01AtanH2 q11EdgeS004G026082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4a8394b0e249af58 : q11EdgeS004G026082P01AtanH1 = N3.frac (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanH1_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 1 5 = q11EdgeS004G026082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH1 = N3.frac (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4a8394b0e249af58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P01AtanH2 = N3.frac (666871676886928924156563481232933657821364899420666749878002982715811) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_942ab8450a1a4c71
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15347664907495187281 : Int) * (666871676886928924156563481232933657821364899420666749878002982715811 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-10234923033159988428734502793029792881379739087350097775897331352147975417465509444799891 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH2) = N3.frac (-10234923033159988428734502793029792881379739087350097775897331352147975417465509444799891) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-10234923033159988428734502793029792881379739087350097775897331352147975417465509444799891 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH2)) = N3.frac (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH2)) = q11EdgeS004G026082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P01AtanDown ^ 2) 1 4 q11EdgeS004G026082P01AtanH2 q11EdgeS004G026082P01AtanH1 q11EdgeS004G026082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb024e5b8c14111f : q11EdgeS004G026082P01AtanH0 = N3.frac (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanH0_exact : hsum (-q11EdgeS004G026082P01AtanDown ^ 2) 0 6 = q11EdgeS004G026082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge8 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (-15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P01AtanH0 = N3.frac (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cb024e5b8c14111f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P01AtanH1 = N3.frac (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4a8394b0e249af58
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15347664907495187281 : Int) * (20996698582916227776214611658928682492961888070592617486909301052614909178391944273071485549 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-322250294014277316843078484541653183532832237686098353087415505969131672064053060627428714699630719390640102269 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH1) = N3.frac (-322250294014277316843078484541653183532832237686098353087415505969131672064053060627428714699630719390640102269) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-322250294014277316843078484541653183532832237686098353087415505969131672064053060627428714699630719390640102269 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH1)) = N3.frac (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P01AtanDown ^ 2)) * q11EdgeS004G026082P01AtanH1)) = q11EdgeS004G026082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P01AtanDown ^ 2) 0 5 q11EdgeS004G026082P01AtanH1 q11EdgeS004G026082P01AtanH0 q11EdgeS004G026082P01AtanH1_exact hBridge33
theorem q11EdgeS004G026082P01AtanP0_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be47641aabdf44bb : q11EdgeS004G026082P01AtanP1 = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanP1_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP1 = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be47641aabdf44bb
  have hBridge2 : q11EdgeS004G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge10 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15347664907495187281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01AtanP0 * (q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15347664907495187281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (15347664907495187281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P01AtanP0 * (q11EdgeS004G026082P01AtanDown ^ 2)) = q11EdgeS004G026082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01AtanDown ^ 2) 0 q11EdgeS004G026082P01AtanP0 q11EdgeS004G026082P01AtanP1 q11EdgeS004G026082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36139535ec19aca4 : q11EdgeS004G026082P01AtanP2 = N3.frac (235550818112759255559238106177264172961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanP2_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP2 = N3.frac (235550818112759255559238106177264172961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_36139535ec19aca4
  have hBridge2 : q11EdgeS004G026082P01AtanP1 = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be47641aabdf44bb
  have hBridge3 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge10 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15347664907495187281 : Int) * (15347664907495187281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (235550818112759255559238106177264172961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01AtanP1 * (q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (235550818112759255559238106177264172961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235550818112759255559238106177264172961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (235550818112759255559238106177264172961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P01AtanP1 * (q11EdgeS004G026082P01AtanDown ^ 2)) = q11EdgeS004G026082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01AtanDown ^ 2) 1 q11EdgeS004G026082P01AtanP1 q11EdgeS004G026082P01AtanP2 q11EdgeS004G026082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa724d6385c58e9c : q11EdgeS004G026082P01AtanP3 = N3.frac (3615155025080976964644546149001900520851426729454271309041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanP3_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP3 = N3.frac (3615155025080976964644546149001900520851426729454271309041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aa724d6385c58e9c
  have hBridge2 : q11EdgeS004G026082P01AtanP2 = N3.frac (235550818112759255559238106177264172961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_36139535ec19aca4
  have hBridge3 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge10 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235550818112759255559238106177264172961 : Int) * (15347664907495187281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3615155025080976964644546149001900520851426729454271309041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01AtanP2 * (q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (3615155025080976964644546149001900520851426729454271309041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3615155025080976964644546149001900520851426729454271309041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3615155025080976964644546149001900520851426729454271309041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P01AtanP2 * (q11EdgeS004G026082P01AtanDown ^ 2)) = q11EdgeS004G026082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01AtanDown ^ 2) 2 q11EdgeS004G026082P01AtanP2 q11EdgeS004G026082P01AtanP3 q11EdgeS004G026082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ec8ee7ce7c87e37 : q11EdgeS004G026082P01AtanP4 = N3.frac (55484187913590193780813816447924427639179735759280004838154690747547323507521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanP4_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP4 = N3.frac (55484187913590193780813816447924427639179735759280004838154690747547323507521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5ec8ee7ce7c87e37
  have hBridge2 : q11EdgeS004G026082P01AtanP3 = N3.frac (3615155025080976964644546149001900520851426729454271309041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aa724d6385c58e9c
  have hBridge3 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge10 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3615155025080976964644546149001900520851426729454271309041 : Int) * (15347664907495187281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (55484187913590193780813816447924427639179735759280004838154690747547323507521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01AtanP3 * (q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (55484187913590193780813816447924427639179735759280004838154690747547323507521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55484187913590193780813816447924427639179735759280004838154690747547323507521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (55484187913590193780813816447924427639179735759280004838154690747547323507521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P01AtanP3 * (q11EdgeS004G026082P01AtanDown ^ 2)) = q11EdgeS004G026082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01AtanDown ^ 2) 3 q11EdgeS004G026082P01AtanP3 q11EdgeS004G026082P01AtanP4 q11EdgeS004G026082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ca60b1460c466da : q11EdgeS004G026082P01AtanP5 = N3.frac (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanP5_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP5 = N3.frac (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8ca60b1460c466da
  have hBridge2 : q11EdgeS004G026082P01AtanP4 = N3.frac (55484187913590193780813816447924427639179735759280004838154690747547323507521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5ec8ee7ce7c87e37
  have hBridge3 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge10 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55484187913590193780813816447924427639179735759280004838154690747547323507521 : Int) * (15347664907495187281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01AtanP4 * (q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P01AtanP4 * (q11EdgeS004G026082P01AtanDown ^ 2)) = q11EdgeS004G026082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01AtanDown ^ 2) 4 q11EdgeS004G026082P01AtanP4 q11EdgeS004G026082P01AtanP5 q11EdgeS004G026082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5713c396789dbff8 : q11EdgeS004G026082P01AtanP6 = N3.frac (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanP6_exact : (q11EdgeS004G026082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P01AtanP6 = N3.frac (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5713c396789dbff8
  have hBridge2 : q11EdgeS004G026082P01AtanP5 = N3.frac (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8ca60b1460c466da
  have hBridge3 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3917609591 : Int) * (3917609591 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (15347664907495187281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P01AtanDown ^ 2) = (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanDown) := pow_two q11EdgeS004G026082P01AtanDown
  have hBridge10 : (q11EdgeS004G026082P01AtanDown ^ 2) = N3.frac (15347664907495187281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851552723762276829620549651605133434799980464194361392262273297937042319686830018812063707040401 : Int) * (15347664907495187281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P01AtanP5 * (q11EdgeS004G026082P01AtanDown ^ 2)) = N3.frac (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P01AtanP5 * (q11EdgeS004G026082P01AtanDown ^ 2)) = q11EdgeS004G026082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P01AtanDown ^ 2) 5 q11EdgeS004G026082P01AtanP5 q11EdgeS004G026082P01AtanP6 q11EdgeS004G026082P01AtanP5_exact hBridge19
def q11EdgeS004G026082P01AtanSeries : QI := ⟨((1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247 : Rat) / (6435 * 2 ^ 481)), ((1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS004G026082P01AtanShifted : QI := ⟨((1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343 : Rat) / (613689422607421875 * 2 ^ 481)), ((377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS004G026082P01AtanPositive : QI := ⟨((826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411 : Rat) / (122737884521484375 * 2 ^ 481)), ((4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G026082P01AtanValue : QI := ⟨((592995248083 : Rat) / 549755813888), ((148248812021 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_18241e8323e8a2b6 : q11EdgeS004G026082P01AtanSeries.lo = N3.frac (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b80c9bb17486cb0b : q11EdgeS004G026082P01AtanSeries.hi = N3.frac (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanSeries_exact : atser q11EdgeS004G026082P01AtanRatio = q11EdgeS004G026082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P01AtanRatio q11EdgeS004G026082P01AtanDown q11EdgeS004G026082P01AtanUp q11EdgeS004G026082P01AtanH0 q11EdgeS004G026082P01AtanP6 q11EdgeS004G026082P01AtanSeries
    q11EdgeS004G026082P01AtanDown_exact q11EdgeS004G026082P01AtanUp_exact q11EdgeS004G026082P01AtanH0_exact q11EdgeS004G026082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P01AtanDown = N3.frac (3917609591) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G026082P01AtanUp = N3.frac (31340876729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082P01AtanH0 = N3.frac (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cb024e5b8c14111f
  have hBridge7 : q11EdgeS004G026082P01AtanP6 = N3.frac (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5713c396789dbff8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3917609591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3917609591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (3917609591 : Int) * (1190107014062386309235776846416037499252653138152963077711024232144276978978028674762252319586571929473436560532611 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (4662374652607176477409171253855202483287849266224296178309586858281829988604830514521619331974351345716510649272608921872101 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanH0) = N3.frac (4662374652607176477409171253855202483287849266224296178309586858281829988604830514521619331974351345716510649272608921872101) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3917609591 : Int) * (13069345855368239186294513967620282882035876045822163472216876908157229458515783205263714113317015935995823728339681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) = N3.frac (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) / (13 : Rat)) = N3.frac (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((4662374652607176477409171253855202483287849266224296178309586858281829988604830514521619331974351345716510649272608921872101 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanH0) - ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) / (13 : Rat))) = N3.frac (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((4662374652607176477409171253855202483287849266224296178309586858281829988604830514521619331974351345716510649272608921872101 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (51200594671086712673009423670232683664796869603200063099126699007463188262669168909817848094612802454357081174088912791480471 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (1144906973082763067380354972914044969247465027442283548949453619134877842457812897399592998909673232211602107506230936035492170780432246843108588537 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanH0) + ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) / (13 : Rat))) = N3.frac (1144906973082763067380354972914044969247465027442283548949453619134877842457812897399592998909673232211602107506230936035492170780432246843108588537) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31340876729 : Int) * 137438953472 - (3917609591 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G026082P01AtanUp - q11EdgeS004G026082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1144906973082763067380354972914044969247465027442283548949453619134877842457812897399592998909673232211602107506230936035492170780432246843108588537 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanH0) + ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P01AtanUp - q11EdgeS004G026082P01AtanDown)) = N3.frac (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082P01AtanSeries.lo = N3.frac (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18241e8323e8a2b6
  have hBridge52 : q11EdgeS004G026082P01AtanSeries.hi = N3.frac (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b80c9bb17486cb0b
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanH0) - ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) / (13 : Rat))) = q11EdgeS004G026082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanH0) + ((q11EdgeS004G026082P01AtanDown * q11EdgeS004G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P01AtanUp - q11EdgeS004G026082P01AtanDown)) = q11EdgeS004G026082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e39d2da95ec44420 : q11EdgeS004G026082P01AtanShifted.lo = N3.frac (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51ede83fabf24d00 : q11EdgeS004G026082P01AtanShifted.hi = N3.frac (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanShifted_exact : atanS q11EdgeS004G026082P01AtanReduced = q11EdgeS004G026082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P01AtanReduced q11EdgeS004G026082P01AtanRatio q11EdgeS004G026082P01AtanIndex q11EdgeS004G026082P01AtanSeries q11EdgeS004G026082P01AtanShifted
    q11EdgeS004G026082P01AtanIndex_exact q11EdgeS004G026082P01AtanRatio_exact q11EdgeS004G026082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P01AtanSeries.lo = N3.frac (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18241e8323e8a2b6
  have hBridge9 : q11EdgeS004G026082P01AtanSeries.hi = N3.frac (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b80c9bb17486cb0b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (1144906973082763067329666384189669123701185698008753192121304718227709779989677465382204442529630754990882437892564261605678660418084223179542922247 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G026082P01AtanSeries.lo) = N3.frac (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (1144906973119303748558809897450645740370584630399827940793382460681060572393183317860606402320642290112719830509227083117807193085137677792172145657 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G026082P01AtanSeries.hi) = N3.frac (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P01AtanShifted.lo = N3.frac (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e39d2da95ec44420
  have hBridge21 : q11EdgeS004G026082P01AtanShifted.hi = N3.frac (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51ede83fabf24d00
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G026082P01AtanSeries.lo) = q11EdgeS004G026082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G026082P01AtanSeries.hi) = q11EdgeS004G026082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3aa4301ccb10a464 : q11EdgeS004G026082P01AtanPositive.lo = N3.frac (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5557bd6bfc3a0574 : q11EdgeS004G026082P01AtanPositive.hi = N3.frac (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P01AtanPositive_exact : atanP q11EdgeS004G026082P01AtanMagnitude = q11EdgeS004G026082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P01AtanMagnitude q11EdgeS004G026082P01AtanReduced q11EdgeS004G026082P01AtanShifted q11EdgeS004G026082P01AtanPositive
    q11EdgeS004G026082P01AtanReduced_exact q11EdgeS004G026082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P01AtanMagnitude = N3.frac (4811871103226800963703) (2579863545575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt7 : (1 : Int) * 2579863545575000000000 < (4811871103226800963703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232007557651800963702 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082P01AtanShifted.lo = N3.frac (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e39d2da95ec44420
  have hBridge24 : q11EdgeS004G026082P01AtanShifted.hi = N3.frac (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51ede83fabf24d00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) - (377136848006834211849951442812592919409853932283698658130758309503162458484451122517160467021434734886251758137911238579313142158593444827835073569581399207744341 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P01AtanShifted.hi) = N3.frac (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1885684240030686268326703432829792806288535094850260487401851564095492833354428082435505123072030592894700092782767370419133888467204860910444819098270113234624343 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P01AtanShifted.lo) = N3.frac (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082P01AtanPositive.lo = N3.frac (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3aa4301ccb10a464
  have hBridge46 : q11EdgeS004G026082P01AtanPositive.hi = N3.frac (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5557bd6bfc3a0574
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082P01AtanShifted.hi) = q11EdgeS004G026082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082P01AtanShifted.lo) = q11EdgeS004G026082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082P01AtanValue_exact : atanI q11EdgeS004G026082P01AtanArgument = q11EdgeS004G026082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P01AtanArgument q11EdgeS004G026082P01AtanMagnitude q11EdgeS004G026082P01AtanPositive q11EdgeS004G026082P01AtanValue
    q11EdgeS004G026082P01AtanMagnitude_exact q11EdgeS004G026082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P01AtanArgument = N3.frac (4811871103226800963703) (2579863545575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2579863545575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579863545574999999999 rfl
  have hInt7 : (0 : Int) * 2579863545575000000000 ≤ (4811871103226800963703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4811871103226800963703 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P01AtanPositive.lo = N3.frac (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3aa4301ccb10a464
  have hBridge10 : q11EdgeS004G026082P01AtanPositive.hi = N3.frac (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5557bd6bfc3a0574
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1185990496166 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 747535335595247486331911147194677253880425692570419550098303103498128300764715466026960921204530580654479708139741552736886427624014127317519366360481112245927936 rfl
  have hInt13 : (826585781118679405268428838497925122939277538653870410304676870032202416799891649018610327397906652696755364538830008752675960344552713140475287749925735412362411 : Int) * 1099511627776 < ((1185990496166 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18778290552343532685902656429247961935775671872371028964298940996091179341836343874244895949917769657314050319969583826689611632891242095703033639518887754072063 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P01AtanPositive.lo) = N3.frac (1185990496166) 1099511627776 := root129_rdn_cert (1185990496166 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1185990496168 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3737676708568443466858675918168776522314201860412313821799527648939375324568444795447643578250599384695045122909467882688395132557949501205227836960208451274801151 rfl
  have hInt17 : (4132928905596881817284355814376487180932567604928182985170729367692401307543850826355704336027340140267865666029800074998606468010018707345196388480688194101239977 : Int) * 1099511627776 ≤ (1185990496168 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93891422169511628230393099950849556766804961801639073513482573531722075964314254058385507521642366863923669389087800129485063726577345860884163039791548725198848 rfl
  have hBridge18 : (rup q11EdgeS004G026082P01AtanPositive.hi) = N3.frac (1185990496168) 1099511627776 := root129_rup_cert (1185990496168 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P01AtanValue.lo = N3.frac (592995248083) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G026082P01AtanValue.hi = N3.frac (148248812021) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185990496166 : Int) * 549755813888 = (592995248083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P01AtanPositive.lo) = q11EdgeS004G026082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1185990496168 : Int) * 137438953472 = (148248812021 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P01AtanPositive.hi) = q11EdgeS004G026082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P01 : EV := ⟨⟨((307075947679 : Rat) / 1099511627776), ((307075947685 : Rat) / 1099511627776)⟩, ⟨((163896641715 : Rat) / 274877906944), ((1311173133723 : Rat) / 2199023255552)⟩, ⟨((592995248083 : Rat) / 549755813888), ((148248812021 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G026082P01AtU_exact : edge q11EdgeS004G026082P01U q11EdgeS004G026082Y = q11EdgeS004G026082P01 := by
  refine q11Edge082_exact q11EdgeS004G026082P01U q11EdgeS004G026082Y q11EdgeS004G026082P01LogArgument q11EdgeS004G026082P01AtanArgument q11EdgeS004G026082P01LogValue q11EdgeS004G026082P01AtanValue q11EdgeS004G026082P01
    q11EdgeS004G026082P01LogArgument_exact q11EdgeS004G026082P01AtanArgument_exact q11EdgeS004G026082P01LogValue_exact q11EdgeS004G026082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P01U = N3.frac (4811871103226800963703) (3007671166742572422500) := rfl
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
  have hInt17 : 0 < (3007671166742572422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007671166742572422499 rfl
  have hInt18 : (0 : Int) * 3007671166742572422500 ≤ (4811871103226800963703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4811871103226800963703 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P01LogValue.lo = N3.frac (163896641715) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G026082P01LogValue.hi = N3.frac (1311173133723) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (163896641715 : Int) * (274877906944 : Int) = (163896641715 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) = N3.frac (163896641715) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1311173133723 : Int) * (2199023255552 : Int) = (1311173133723 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) = N3.frac (1311173133723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P01AtanValue.lo = N3.frac (592995248083) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G026082P01AtanValue.hi = N3.frac (148248812021) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((163896641715 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-110981265229 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) - (1 : Rat)) = N3.frac (-110981265229) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (826742355090016729955135651840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4811871103226800963703 : Int) * (-110981265229 : Int) * (826742355090016729955135651840000 : Int) = (-534027543154974435493915444982987 : Int) * 3007671166742572422500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) - (1 : Rat))) = N3.frac (-534027543154974435493915444982987) (826742355090016729955135651840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (592995248083 : Int) * (5167139719312604562219597824 : Int) = (4780771322589172193383515625 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.lo) = N3.frac (4780771322589172193383515625) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (826742355090016729955135651840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28508357072069542412246056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-534027543154974435493915444982987 : Int) * 5167139719312604562219597824 + (4780771322589172193383515625 : Int) * 826742355090016729955135651840000) * (28508357072069542412246056960000 : Int) = (7961926498596314325774036379897 : Int) * 826742355090016729955135651840000 * 5167139719312604562219597824 := rfl
  have hBridge57 : ((q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.lo)) = N3.frac (7961926498596314325774036379897) (28508357072069542412246056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1311173133723 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-887850121829 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) - (1 : Rat)) = N3.frac (-887850121829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3007671166742572422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4811871103226800963703 : Int) * (-887850121829 : Int) * (6613938840720133839641085214720000 : Int) = (-4272220345225359870641643156972787 : Int) * 3007671166742572422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) - (1 : Rat))) = N3.frac (-4272220345225359870641643156972787) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1291784929828151140554899456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (148248812021 : Int) * (1291784929828151140554899456 : Int) = (1195192830649308566740859375 : Int) * 1203068466697028969 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.hi) = N3.frac (1195192830649308566740859375) (1291784929828151140554899456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1291784929828151140554899456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6613938840720133839641085214720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4272220345225359870641643156972787 : Int) * 1291784929828151140554899456 + (1195192830649308566740859375 : Int) * 6613938840720133839641085214720000) * (6613938840720133839641085214720000 : Int) = (1847166947699099991071556843027213 : Int) * 6613938840720133839641085214720000 * 1291784929828151140554899456 := rfl
  have hBridge77 : ((q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.hi)) = N3.frac (1847166947699099991071556843027213) (6613938840720133839641085214720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28508357072069542412246056960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (307075947679 : Int) * 28508357072069542412246056960000 ≤ (7961926498596314325774036379897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27425305413617055295378997379072 rfl
  have hInt80 : (7961926498596314325774036379897 : Int) * 1099511627776 < ((307075947679 : Int)+1) * 28508357072069542412246056960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083051658452487116867059580927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.lo))) = N3.frac (307075947679) 1099511627776 := root129_rdn_cert (307075947679 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6613938840720133839641085214720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((307075947685 : Int)-1) * 6613938840720133839641085214720000 < (1847166947699099991071556843027213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511461206170602239018054386188287 rfl
  have hInt84 : (1847166947699099991071556843027213 : Int) * 1099511627776 ≤ (307075947685 : Int) * 6613938840720133839641085214720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6102477634549531600623030828531712 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.hi))) = N3.frac (307075947685) 1099511627776 := root129_rup_cert (307075947685 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P01.g.lo = N3.frac (307075947679) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (307075947679 : Int) * 1099511627776 = (307075947679 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.lo))) = q11EdgeS004G026082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P01.g.hi = N3.frac (307075947685) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (307075947685 : Int) * 1099511627776 = (307075947685 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P01AtanValue.hi))) = q11EdgeS004G026082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P01.l.lo = N3.frac (163896641715) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (163896641715 : Int) * 274877906944 = (163896641715 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.lo) = q11EdgeS004G026082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P01.l.hi = N3.frac (1311173133723) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1311173133723 : Int) * 2199023255552 = (1311173133723 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P01LogValue.hi) = q11EdgeS004G026082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P01.a.lo = N3.frac (592995248083) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (592995248083 : Int) * 549755813888 = (592995248083 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G026082P01AtanValue.lo = q11EdgeS004G026082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P01.a.hi = N3.frac (148248812021) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (148248812021 : Int) * 137438953472 = (148248812021 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G026082P01AtanValue.hi = q11EdgeS004G026082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P01_exact : edge (q11EdgeS004G026082X - pinnedEdge 1) q11EdgeS004G026082Y = q11EdgeS004G026082P01 := by
  rw [q11EdgeS004G026082P01U_exact]
  exact q11EdgeS004G026082P01AtU_exact

end Li2Lean.P0.Q11Data
end
